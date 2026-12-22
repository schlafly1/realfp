"""Locate a Lean project that depends on realfp, write generated Lean files, run Lean, parse
the outcome.  Nothing in this module is trusted: it only runs ``lake lean`` and reads what Lean
prints; see :mod:`realfp.result` for the rule that decides ``Result.proved``."""
from __future__ import annotations

import json
import os
import re
import shutil
import signal
import subprocess
import sys
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple, Union

from ._version import LEAN_TOOLCHAIN, REALFP_REV, REALFP_URL
from .result import Result, judge, parse_json_output, parse_output, untrusted_source_issues

PathLike = Union[str, "os.PathLike[str]"]

_LAKEFILES = ("lakefile.lean", "lakefile.toml")
_REALFP_PKGS = ("realfp_mathlib", "realfp_core", "interval64")  # `interval64`: core name before the rename


class RealfpError(RuntimeError):
    """Setup problem (no lake, no project, ...). Never raised for a failed proof."""


def find_lake(explicit: Optional[PathLike] = None) -> Optional[str]:
    """Path of the ``lake`` executable: ``explicit``, ``$REALFP_LAKE``, ``PATH``, then elan's
    default install directory (``~/.elan/bin``; ``%USERPROFILE%\\.elan\\bin`` on Windows)."""
    cands: List[Optional[str]] = [str(explicit) if explicit else None, os.environ.get("REALFP_LAKE")]
    for c in cands:
        if c:
            p = shutil.which(c) or (c if os.path.isfile(c) else None)
            if p:
                return p
    p = shutil.which("lake")
    if p:
        return p
    home = Path(os.path.expanduser("~"))
    for name in ("lake", "lake.exe"):
        q = home / ".elan" / "bin" / name
        if q.is_file():
            return str(q)
    return None


def _probe_lake(path: str) -> Tuple[bool, str]:
    """Run ``lake --version``.  A path that exists but cannot be executed (for example
    Smart App Control blocking an elan toolchain on Windows) is not ok.
    The first call in a project directory may download the toolchain, so the
    timeout is a few minutes, not a few seconds."""
    try:
        proc = subprocess.run([path, "--version"], capture_output=True, text=True,
                              encoding="utf-8", errors="replace", timeout=180)
        text = (proc.stdout or "").strip() or (proc.stderr or "").strip()
        if proc.returncode == 0:
            return True, text
        return False, text or f"exit {proc.returncode}"
    except Exception as e:
        return False, f"error: {e}"


def _read(p: Path) -> str:
    try:
        return p.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return ""


def _is_lake_dir(d: Path) -> bool:
    return any((d / f).is_file() for f in _LAKEFILES)


def _depends_on_realfp(d: Path) -> Optional[str]:
    """``"mathlib"`` if the project can import ``RealFPMathlib``, ``"core"`` if only
    ``Interval64``, else None."""
    text = "\n".join(_read(d / f) for f in _LAKEFILES) + "\n" + _read(d / "lake-manifest.json")
    if "realfp_mathlib" in text:
        return "mathlib"
    if "realfp_core" in text or "interval64" in text:   # `interval64`: core name before the rename
        return "core"
    return None


_DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|nonrec\s+)*"
    r"(?:theorem|lemma)\s+(?P<name>[^\s:({\[⦃]+)")
_NS_RE = re.compile(r"^(namespace|section|end)\b\s*(?P<n>[^\s]*)")


def find_theorems(source: str) -> List[str]:
    """Fully qualified names of top-level ``theorem``/``lemma`` declarations (tracks
    ``namespace``/``section``/``end``).  ``private`` declarations are skipped (their mangled
    names cannot be printed)."""
    stack: List[str] = []   # entries: namespace name or "" for a section
    names: List[str] = []
    for line in source.splitlines():
        m = _NS_RE.match(line)
        if m:
            kw, n = m.group(1), m.group("n")
            if kw == "namespace":
                stack.extend(n.split("."))
                # remember how many components to pop
                stack.append(f"\0{len(n.split('.'))}")
            elif kw == "section":
                stack.append("\0s")
            elif kw == "end":
                if stack:
                    top = stack.pop()
                    if top.startswith("\0") and top[1:].isdigit():
                        for _ in range(int(top[1:])):
                            stack.pop()
            continue
        d = _DECL_RE.match(line)
        if d and "private" not in line.split("theorem")[0].split("lemma")[0]:
            n = d.group("name")
            ns = [s for s in stack if not s.startswith("\0")]
            if n.startswith("_root_."):
                names.append(n[len("_root_."):])
            else:
                names.append(".".join(ns + [n]))
    return names


_EXAMPLE_RE = re.compile(r"^((?:@\[[^\]]*\]\s*)*)example\b", re.M)


def name_examples(source: str) -> (str, List[str]):
    """Turn each top-level ``example`` into ``theorem realfpExample<k>`` so that its axioms can be
    printed.  (An ``example`` whose type is not a proposition will then fail: pass
    ``examples=False`` to ``check_file`` in that case.)"""
    names: List[str] = []

    def sub(m):
        k = len(names) + 1
        nm = f"realfpExample{k}"
        names.append(nm)
        return f"{m.group(1)}theorem {nm}"
    return _EXAMPLE_RE.sub(sub, source), names


def _kill_tree(proc: subprocess.Popen) -> None:
    try:
        if os.name == "posix":
            os.killpg(os.getpgid(proc.pid), signal.SIGKILL)
        else:
            subprocess.run(["taskkill", "/F", "/T", "/PID", str(proc.pid)],
                           capture_output=True, check=False)
    except Exception:
        try:
            proc.kill()
        except Exception:
            pass


class Job:
    """A Lean run started by :meth:`Project.submit`, detached from the calling thread (output
    goes to a log file, so long checks can be polled or resumed)."""

    def __init__(self, project: "Project", proc: subprocess.Popen, path: Path, log: Path,
                 source: str, declarations: List[str], allow_native: bool, cmd: List[str]):
        self.project, self.proc, self.path, self.log = project, proc, path, log
        self.source, self.declarations, self.allow_native, self.cmd = source, declarations, allow_native, cmd
        self.t0 = time.time()
        self._result: Optional[Result] = None

    def poll(self) -> Optional[Result]:
        if self._result is None and self.proc.poll() is not None:
            self._result = self._finish(False)
        return self._result

    def wait(self, timeout: Optional[float] = None) -> Result:
        if self._result is None:
            try:
                self.proc.wait(timeout=timeout)
                self._result = self._finish(False)
            except subprocess.TimeoutExpired:
                _kill_tree(self.proc)
                self.proc.wait()
                self._result = self._finish(True)
        return self._result

    def _finish(self, timed_out: bool) -> Result:
        out = _read(self.log)
        return self.project._judge(out, "", self.proc.returncode if not timed_out else -9, self.path,
                                   self.source, self.declarations, self.allow_native,
                                   time.time() - self.t0, self.cmd, timed_out)


class Project:
    """A Lean project in which ``import RealFPMathlib`` (or ``import Interval64``) works.

    Args:
        path: project directory (contains ``lakefile.lean``/``lakefile.toml``).  ``None``: use
            ``$REALFP_PROJECT``, else search upwards from the current directory.
        lake: path of ``lake`` (default: ``$REALFP_LAKE``, ``PATH``, ``~/.elan/bin``).
        gen_dir: sub-directory for generated ``.lean`` files (created on demand).
        env: extra environment variables for Lean (e.g. ``{"IV64_BACKEND": "pure"}``).

    Lean is run as ``lake lean <file>`` with an argument list (no shell), so the same code works
    on Linux, macOS, WSL and native Windows.  ``lake lean`` (not ``lake env lean``) is used on
    purpose: it also loads the compiled realfp kernels in the C-backend build.
    """

    def __init__(self, path: Optional[PathLike] = None, lake: Optional[PathLike] = None,
                 gen_dir: str = "RealfpGen", env: Optional[Dict[str, str]] = None,
                 timeout: Optional[float] = None):
        if path is None:
            path = os.environ.get("REALFP_PROJECT") or self._search_up(Path.cwd())
            if path is None:
                raise RealfpError("no Lean project found: pass Project(path), set $REALFP_PROJECT, "
                                  "or create one with realfp.init(dir)")
        self.path = Path(path).resolve()
        if not _is_lake_dir(self.path):
            raise RealfpError(f"{self.path} has no lakefile.lean / lakefile.toml")
        self.kind = _depends_on_realfp(self.path)
        self.lake = find_lake(lake)
        self.lake_ok, self.lake_version = _probe_lake(self.lake) if self.lake else (False, "")
        self.gen_dir = gen_dir
        self.env = dict(env or {})
        self.timeout = timeout

    # ---- discovery -------------------------------------------------------------------------
    @staticmethod
    def _search_up(start: Path) -> Optional[Path]:
        for d in [start, *start.parents]:
            if _is_lake_dir(d) and _depends_on_realfp(d):
                return d
        return None

    @classmethod
    def find(cls, start: Optional[PathLike] = None, **kw) -> "Project":
        """Project containing ``start`` (default: the current directory) or ``$REALFP_PROJECT``."""
        if start is None and os.environ.get("REALFP_PROJECT"):
            return cls(os.environ["REALFP_PROJECT"], **kw)
        p = cls._search_up(Path(start or Path.cwd()).resolve())
        if p is None:
            raise RealfpError("no Lean project with a realfp dependency found above "
                              f"{start or Path.cwd()}")
        return cls(p, **kw)

    def available(self) -> bool:
        """``lake`` found, runnable (``lake --version`` exits 0), and the project depends on realfp."""
        return bool(self.lake and self.kind and self.lake_ok)

    def info(self) -> Dict[str, object]:
        """Facts about the setup (for diagnostics; not used for any proof decision)."""
        tc = _read(self.path / "lean-toolchain").strip()
        d: Dict[str, object] = {
            "project": str(self.path), "lake": self.lake, "realfp_dependency": self.kind,
            "lean_toolchain": tc, "expected_toolchain": LEAN_TOOLCHAIN,
            "toolchain_matches": tc == LEAN_TOOLCHAIN,
            "platform": sys.platform,
            "backend_env": os.environ.get("IV64_BACKEND") or self.env.get("IV64_BACKEND"),
            "lake_ok": self.lake_ok,
        }
        if self.lake:
            d["lake_version"] = self.lake_version
        return d

    # ---- running Lean ----------------------------------------------------------------------
    def _need_lake(self) -> str:
        if not self.lake:
            raise RealfpError("`lake` not found: install elan (https://github.com/leanprover/elan) "
                              "or set $REALFP_LAKE")
        return self.lake

    def _environ(self) -> Dict[str, str]:
        e = dict(os.environ)
        e.update(self.env)
        return e

    def write(self, name: str, source: str) -> Path:
        """Write ``source`` to ``<project>/<gen_dir>/<name>.lean`` and return the path."""
        d = self.path / self.gen_dir
        d.mkdir(parents=True, exist_ok=True)
        stem = re.sub(r"[^A-Za-z0-9_.-]", "_", name)
        if stem.endswith(".lean"):
            stem = stem[:-5]
        p = d / f"{stem}.lean"
        p.write_text(source, encoding="utf-8", newline="\n")
        return p

    def _judge(self, stdout, stderr, rc, path, source, declarations, allow_native, secs, cmd,
               timed_out=False) -> Result:
        text = stdout + ("\n" + stderr if stderr else "")
        axiom_line = source.count("\n") - len(declarations) + 1 if source else None
        parsed = parse_json_output(text, str(path), axiom_line)
        msgs, axioms, encl, info = parsed if parsed is not None else parse_output(text, str(path))
        if timed_out:
            proved, reason, trust = False, "timed out", "none"
        else:
            proved, reason, trust = judge(rc, msgs, axioms, declarations, source, allow_native)
        return Result(
            proved=proved, reason=reason, returncode=rc,
            errors=[m for m in msgs if m.severity == "error"],
            warnings=[m for m in msgs if m.severity == "warning"],
            axioms={k: v for k, v in axioms.items()}, trust=trust, enclosures=encl, info=info,
            declarations=list(declarations), stdout=stdout, stderr=stderr, seconds=secs,
            source=source, path=str(path), command=list(cmd), timed_out=timed_out)

    def run_file(self, path: PathLike, source: str = "", declarations: Sequence[str] = (),
                 allow_native: bool = False, timeout: Optional[float] = None) -> Result:
        """Run ``lake lean path`` and judge the output (the file must already end with the
        ``#print axioms`` lines for ``declarations``; :meth:`check` does that for you)."""
        lake = self._need_lake()
        cmd = [lake, "lean", str(path), "--", "--json"]
        t0 = time.time()
        proc = subprocess.Popen(cmd, cwd=self.path, env=self._environ(), stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, text=True, encoding="utf-8", errors="replace",
                                start_new_session=(os.name == "posix"))
        to = timeout if timeout is not None else self.timeout
        timed_out = False
        try:
            out, err = proc.communicate(timeout=to)
        except subprocess.TimeoutExpired:
            _kill_tree(proc)
            out, err = proc.communicate()
            timed_out = True
        return self._judge(out or "", err or "", proc.returncode, path, source,
                           list(declarations), allow_native, time.time() - t0, cmd, timed_out)

    def submit(self, name: str, source: str, declarations: Sequence[str] = (),
               allow_native: bool = False) -> Job:
        """Start the check in the background (output in ``<gen_dir>/<name>.log``), for runs that
        take minutes.  Returns a :class:`Job`; ``job.wait()`` gives the :class:`Result`."""
        lake = self._need_lake()
        full = self._with_axioms(source, declarations)
        p = self.write(name, full)
        log = p.with_suffix(".log")
        cmd = [lake, "lean", str(p), "--", "--json"]
        with open(log, "w", encoding="utf-8") as fh:
            proc = subprocess.Popen(cmd, cwd=self.path, env=self._environ(), stdout=fh,
                                    stderr=subprocess.STDOUT, text=True,
                                    start_new_session=(os.name == "posix"))
        return Job(self, proc, p, log, full, list(declarations), allow_native, cmd)

    @staticmethod
    def _with_axioms(source: str, declarations: Sequence[str]) -> str:
        s = source if source.endswith("\n") else source + "\n"
        return s + "".join(f"#print axioms {d}\n" for d in declarations)

    def check(self, source: str, declarations: Sequence[str] = (), name: str = "Check",
              allow_native: bool = False, timeout: Optional[float] = None) -> Result:
        """Write ``source`` (plus ``#print axioms`` for each declaration), run Lean, judge.

        ``proved`` is True only if Lean succeeded and every declaration in ``declarations``
        depends on standard axioms only (the ``native_decide`` axiom is accepted when
        ``allow_native``).  With no ``declarations`` nothing can be proved."""
        full = self._with_axioms(source, declarations)
        p = self.write(name, full)
        return self.run_file(p, full, declarations, allow_native, timeout)

    def check_file(self, path: PathLike, declarations: Optional[Sequence[str]] = None,
                   allow_native: bool = False, examples: bool = True,
                   timeout: Optional[float] = None, replay: bool = False) -> Result:
        """Check an existing ``.lean`` file without modifying it.

        A copy with ``#print axioms`` appended is run.  ``declarations`` defaults to every
        top-level ``theorem``/``lemma`` and, if ``examples`` is true, to every top-level
        ``example`` (renamed ``realfpExample<k>`` in the copy so its axioms can be printed).

        The file is treated as untrusted: it is refused before Lean runs if it contains a
        construct that could spoof the verdict (syntax/macro/elaborator extensions, code run at
        elaboration time, ``implemented_by``/``extern``/``unsafe``, ``axiom``, ``debug.*``
        options, imports outside Lean/Mathlib/realfp; see
        :data:`realfp.result.UNTRUSTED_SOURCE_PATTERNS`).

        ``replay=True`` (stronger, slower): the verdict does not come from printed text at all.
        The file is compiled to an ``.olean``, every declaration in it is re-checked by the
        kernel with the toolchain's ``leanchecker``, and the axioms are collected from the
        ``.olean`` by a separate Lean program that runs none of the file's code."""
        src = Path(path).read_text(encoding="utf-8")
        decls: List[str]
        if declarations is None:
            decls = find_theorems(src)
            if examples:
                src, ex = name_examples(src)
                decls += ex
        else:
            decls = list(declarations)
        issues = untrusted_source_issues(src)
        if issues:
            return Result(proved=False, reason="refused (untrusted file): " + issues[0],
                          declarations=list(decls), source=src, path=str(path),
                          extra={"guard_issues": issues})
        stem = Path(path).stem
        if replay:
            return self._check_replay(src, decls, name=f"_checked_{stem}",
                                      allow_native=allow_native, timeout=timeout)
        return self.check(src, decls, name=f"_checked_{stem}", allow_native=allow_native,
                          timeout=timeout)

    # ---- replay mode -----------------------------------------------------------------------
    _AXIOMS_OF = """import Lean
open Lean

/-- `lean --run axioms_of.lean Module decl...`: for each declaration print `AXIOMS <decl> <ax>...`
(or `MISSING <decl>`), computed from the imported `.olean`. No code of the module is run. -/
def main (args : List String) : IO UInt32 := do
  let mod :: decls := args | IO.eprintln "usage: axioms_of Module decl..."; return 2
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := mod.toName }] {} (trustLevel := 0) (loadExts := false)
  for d in decls do
    let n := d.toName
    if !env.contains n then
      IO.println s!"MISSING {d}"
      continue
    let (a, _) ← (collectAxioms n : CoreM (Array Name)).toIO { fileName := "", fileMap := default } { env }
    IO.println s!"AXIOMS {d}{String.join (a.toList.map (fun x => s!" {x}"))}"
  return 0
"""

    def _check_replay(self, source: str, declarations: Sequence[str], name: str,
                      allow_native: bool, timeout: Optional[float]) -> Result:
        """Compile ``source`` to an ``.olean``, replay it with ``leanchecker``, collect axioms from
        the ``.olean`` with a separate program, then apply :func:`realfp.result.judge`."""
        import tempfile
        lake = self._need_lake()
        p = self.write(name, source)
        tmp = Path(tempfile.mkdtemp(prefix="realfp_replay_"))
        mod = "RealfpReplayCheck"
        olean = tmp / f"{mod}.olean"
        to = timeout if timeout is not None else self.timeout
        t0 = time.time()
        cmd = [lake, "lean", str(p), "--", "--json", "-o", str(olean)]
        env = self._environ()

        def run(c, e=None):
            try:
                pr = subprocess.run(c, cwd=self.path, env=e or env, capture_output=True, text=True,
                                    encoding="utf-8", errors="replace", timeout=to)
                return pr.returncode, pr.stdout or "", pr.stderr or ""
            except subprocess.TimeoutExpired:
                return None, "", "timed out"

        rc, out, err = run(cmd)
        if rc is None:
            return self._judge("", "", -9, p, source, [], allow_native, time.time() - t0, cmd, True)
        parsed = parse_json_output(out + "\n" + err, str(p), None)
        msgs = parsed[0] if parsed is not None else parse_output(out + "\n" + err, str(p))[0]
        base = dict(returncode=rc, errors=[m for m in msgs if m.severity == "error"],
                    warnings=[m for m in msgs if m.severity == "warning"],
                    declarations=list(declarations), stdout=out, stderr=err, source=source,
                    path=str(p), command=list(cmd))

        def fail(reason: str, **kw) -> Result:
            return Result(proved=False, reason=reason, seconds=time.time() - t0, **base, **kw)

        if rc != 0 or not olean.is_file():
            pr, reason, _ = judge(rc, msgs, {}, list(declarations), source, allow_native)
            return fail(reason if not pr else "Lean did not write the .olean")
        # 1. kernel replay of every declaration of the compiled module
        e2 = dict(env)
        e2["LEAN_PATH"] = str(tmp) + (os.pathsep + e2["LEAN_PATH"] if e2.get("LEAN_PATH") else "")
        rc2, out2, err2 = run([lake, "env", "leanchecker", mod], e2)
        if rc2 != 0:
            first = next((ln for ln in (out2 + "\n" + err2).splitlines()
                          if ln.strip() and "repository has local changes" not in ln
                          and not ln.startswith("  ")), "")
            return fail(f"leanchecker rejected the compiled file: {first}" if rc2 is not None
                        else "leanchecker timed out", extra={"leanchecker": out2 + err2})
        # 2. axioms from the .olean, by a program that runs none of the file's code
        script = tmp / "axioms_of.lean"
        script.write_text(self._AXIOMS_OF, encoding="utf-8", newline="\n")
        rc3, out3, err3 = run([lake, "env", "lean", "--run", str(script), mod, *declarations], e2)
        if rc3 != 0:
            return fail("axiom collection failed: " + (err3.strip().splitlines() or ["?"])[-1])
        axioms: Dict[str, List[str]] = {}
        for ln in out3.splitlines():
            parts = ln.split()
            if len(parts) >= 2 and parts[0] == "AXIOMS":
                axioms[parts[1]] = parts[2:]
        proved, reason, trust = judge(rc, msgs, axioms, list(declarations), source, allow_native)
        if not proved and reason.startswith("no `#print axioms` output"):
            reason = reason.replace("no `#print axioms` output for", "declaration not found in the .olean:")
        shutil.rmtree(tmp, ignore_errors=True)
        return Result(proved=proved, reason=reason, axioms=axioms, trust=trust,
                      seconds=time.time() - t0, extra={"replay": True}, **base)

    def build(self, target: Optional[str] = None, timeout: Optional[float] = None) -> Result:
        """``lake build [target]``: ``proved`` is not meaningful for a build, only ``returncode``."""
        lake = self._need_lake()
        cmd = [lake, "build"] + ([target] if target else [])
        t0 = time.time()
        p = subprocess.run(cmd, cwd=self.path, env=self._environ(), capture_output=True, text=True,
                           encoding="utf-8", errors="replace",
                           timeout=timeout if timeout is not None else self.timeout)
        return self._judge(p.stdout, p.stderr, p.returncode, self.path / "build", "", [], False,
                           time.time() - t0, cmd)

    def update(self, timeout: Optional[float] = None) -> subprocess.CompletedProcess:
        """``lake update`` (fetches realfp and Mathlib; needs the network, slow the first time)."""
        return subprocess.run([self._need_lake(), "update"], cwd=self.path, env=self._environ(),
                              text=True, capture_output=True, timeout=timeout)

    def cache_get(self, timeout: Optional[float] = None) -> subprocess.CompletedProcess:
        """``lake exe cache get`` (download prebuilt Mathlib)."""
        return subprocess.run([self._need_lake(), "exe", "cache", "get"], cwd=self.path,
                              env=self._environ(), text=True, capture_output=True, timeout=timeout)


#: Alias: a "session" is a project plus its run settings.
Session = Project


def _toml_path(p: str) -> str:
    return p.replace("\\", "/")


def init(directory: PathLike, name: str = "realfp_project", realfp_path: Optional[PathLike] = None,
         rev: Optional[str] = None, overwrite: bool = False, fetch: bool = False) -> Project:
    """Scaffold a minimal Lean project that depends on realfp, and return it as a Project.

    Writes ``lean-toolchain`` (the toolchain realfp is pinned to), ``lakefile.toml`` (the
    snippet from the realfp README / GETTING_STARTED: ``realfp_mathlib`` from git at ``rev``
    (default ``v0.3.0``) or, if ``realfp_path`` is given, from that local checkout), and a
    ``RealfpGen/`` directory.  Existing files are never overwritten unless ``overwrite=True``.
    Mathlib comes with ``realfp_mathlib``: do not require it yourself.

    With ``fetch=True`` also runs ``lake update`` and ``lake exe cache get`` (network, slow).
    """
    d = Path(directory)
    d.mkdir(parents=True, exist_ok=True)
    tc = d / "lean-toolchain"
    lf = d / "lakefile.toml"
    for f in (tc, lf):
        if f.exists() and not overwrite:
            raise RealfpError(f"{f} exists; pass overwrite=True to replace it")
    if realfp_path is not None:
        rp = Path(realfp_path)
        if (rp / "RealFPMathlib" / "lakefile.lean").is_file():
            rp = rp / "RealFPMathlib"
        if not (rp / "lakefile.lean").is_file():
            raise RealfpError(f"{rp} is not a realfp checkout (no RealFPMathlib/lakefile.lean)")
        rel = os.path.relpath(rp.resolve(), d.resolve()) if _same_drive(rp, d) else str(rp.resolve())
        req = f'name = "realfp_mathlib"\npath = "{_toml_path(rel)}"\n'
    else:
        req = (f'name = "realfp_mathlib"\ngit = "{REALFP_URL}"\nrev = "{rev or REALFP_REV}"\n'
               'subDir = "RealFPMathlib"\n')
    safe = re.sub(r"[^A-Za-z0-9_]", "_", name)
    tc.write_text(LEAN_TOOLCHAIN + "\n", encoding="utf-8", newline="\n")
    lf.write_text(f'name = "{safe}"\ndefaultTargets = ["RealfpGen"]\n\n[[require]]\n{req}\n'
                  '[[lean_lib]]\nname = "RealfpGen"\n', encoding="utf-8", newline="\n")
    (d / "RealfpGen").mkdir(exist_ok=True)
    proj = Project(d)
    if fetch:
        proj.update()
        proj.cache_get()
    return proj


def _same_drive(a: PathLike, b: PathLike) -> bool:
    return os.path.splitdrive(str(Path(a).resolve()))[0] == os.path.splitdrive(str(Path(b).resolve()))[0]
