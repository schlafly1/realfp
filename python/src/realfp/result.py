"""Structured result of a Lean run, and the (deliberately strict) rule for ``proved``.

``Result.proved`` is the only thing in this package that says "this is a proof".  It is
computed from Lean's own output and nothing else:

* Lean exited with status 0, and printed no error message for the file;
* every declaration the run was supposed to prove was compiled and ``#print axioms`` was
  printed for it;
* the axioms of every such declaration are among ``propext``, ``Classical.choice``,
  ``Quot.sound`` -- plus, only if the caller said native mode is acceptable, the
  ``native_decide`` axiom (``Lean.ofReduceBool`` / ``<decl>._native.native_decide.ax_*``).
  ``sorryAx`` or any other axiom makes ``proved`` false;
* the source does not contain a switch that disables the kernel.

Numbers parsed from Lean's output (``Result.enclosures``) are for display only.
"""
from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import Dict, List, Optional

STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
NATIVE_AXIOM_RE = re.compile(r"(^Lean\.ofReduceBool$)|(\._native\.native_decide\.ax_)|(^Lean\.trustCompiler$)")

_MSG_RE = re.compile(
    r"^(?P<file>.+?):(?P<line>\d+):(?P<col>\d+): (?P<sev>error|warning|info)(?:\([^)]*\))?(?:: ?(?P<msg>.*))?$")
_AX_RE = re.compile(r"'(?P<name>[^']+)' depends on axioms: \[(?P<axs>.*?)\]", re.S)
_NOAX_RE = re.compile(r"'(?P<name>[^']+)' does not depend on any axioms")
_ENCL_RE = re.compile(r"^REALFP_ENCL\s+(?P<tag>\S+)\s+(?P<body>.*)$")

#: Source patterns that can make a Lean file prove something false without an axiom showing
#: up in ``#print axioms``; a file containing one is never reported as proved.
KERNEL_BYPASS_RE = re.compile(r"skipKernelTC")


@dataclass
class Message:
    file: str
    line: int
    col: int
    severity: str
    text: str

    def __str__(self) -> str:
        return f"{self.file}:{self.line}:{self.col}: {self.severity}: {self.text}"


@dataclass
class Result:
    """Outcome of checking one Lean file.

    Attributes:
        proved: True only under the rule in the module docstring.
        reason: when ``proved`` is False, one line saying why.
        returncode: exit status of ``lake lean``.
        errors / warnings: messages Lean attached to the checked file.
        axioms: ``{declaration: [axiom, ...]}`` from ``#print axioms``.
        trust: ``"kernel"`` (standard axioms only), ``"native"`` (the ``native_decide`` axiom is
            used: the Lean compiler is trusted), or ``"none"`` when nothing was proved.
        enclosures: ``{tag: text}`` for ``REALFP_ENCL`` lines the emitter asked Lean to print.
            Display only: never evidence of a proof.
        info: other plain output lines (``#eval`` / ``#realfp_min`` output).
        statement: the statement that was claimed (set by the emitters).
        stdout, stderr, seconds, source, path, command: raw material, for debugging.
    """
    proved: bool
    reason: str = ""
    returncode: int = -1
    errors: List[Message] = field(default_factory=list)
    warnings: List[Message] = field(default_factory=list)
    axioms: Dict[str, List[str]] = field(default_factory=dict)
    trust: str = "none"
    enclosures: Dict[str, str] = field(default_factory=dict)
    info: List[str] = field(default_factory=list)
    declarations: List[str] = field(default_factory=list)
    stdout: str = ""
    stderr: str = ""
    seconds: float = 0.0
    source: str = ""
    path: str = ""
    command: List[str] = field(default_factory=list)
    timed_out: bool = False
    statement: Optional[str] = None

    @property
    def native(self) -> bool:
        """The proof relies on ``native_decide`` (trusts the Lean compiler)."""
        return self.trust == "native"

    def __bool__(self) -> bool:  # `if result:` means proved
        return self.proved

    def summary(self) -> str:
        if self.proved:
            t = ("native_decide axiom used (trusts the Lean compiler)" if self.native
                 else "standard axioms only")
            return f"PROVED ({t}); {len(self.declarations)} declaration(s), {self.seconds:.1f}s"
        return f"NOT PROVED: {self.reason}"

    def __str__(self) -> str:
        lines = [self.summary()]
        for d, axs in self.axioms.items():
            lines.append(f"  {d}: axioms [{', '.join(axs)}]")
        for e in self.errors[:5]:
            lines.append("  " + str(e).replace("\n", "\n    "))
        return "\n".join(lines)


def parse_output(text: str, path: str):
    """Split Lean's combined output into (messages for ``path``, axioms, enclosures, info)."""
    base = path.replace("\\", "/").rsplit("/", 1)[-1]
    msgs: List[Message] = []
    info: List[str] = []
    encl: Dict[str, str] = {}
    cur: Optional[Message] = None
    other_cur = False
    for raw in text.splitlines():
        m = _MSG_RE.match(raw)
        if m:
            f = m.group("file")
            mine = f.replace("\\", "/").rsplit("/", 1)[-1] == base
            if mine:
                cur = Message(f, int(m.group("line")), int(m.group("col")), m.group("sev"),
                              m.group("msg") or "")
                msgs.append(cur)
                other_cur = False
            else:
                cur = None
                other_cur = True  # a message about a library file (replayed warnings)
            continue
        if raw.startswith(("warning:", "error:")) and not raw.startswith("error: ["):
            # lake-level line (e.g. "warning: mathlib: repository has local changes")
            cur = None
            other_cur = True
            if raw.startswith("error:"):
                msgs.append(Message("lake", 0, 0, "error", raw[len("error:"):].strip()))
            continue
        if cur is not None:
            cur.text += "\n" + raw
            continue
        if other_cur and (raw.startswith((" ", "\t")) or raw == "" or raw.startswith(
                ("Hint:", "Note:", "[apply]"))):
            continue
        other_cur = False
        em = _ENCL_RE.match(raw)
        if em:
            encl[em.group("tag")] = em.group("body").strip()
        else:
            info.append(raw)
    # `#print axioms` output is plain text, possibly spanning several lines.
    joined = "\n".join(info)
    axioms: Dict[str, List[str]] = {}
    for am in _AX_RE.finditer(joined):
        axioms[am.group("name")] = [a.strip() for a in re.split(r",\s*", am.group("axs").replace("\n", " ")) if a.strip()]
    for nm in _NOAX_RE.finditer(joined):
        axioms[nm.group("name")] = []
    return msgs, axioms, encl, info


def judge(returncode: int, msgs: List[Message], axioms: Dict[str, List[str]],
          declarations: List[str], source: str, allow_native: bool):
    """Apply the rule for ``proved``; returns ``(proved, reason, trust)``."""
    errors = [m for m in msgs if m.severity == "error"]
    if returncode != 0:
        return False, f"Lean exited with status {returncode}" + (
            f": {errors[0].text.splitlines()[0]}" if errors else ""), "none"
    if errors:
        return False, "Lean reported an error: " + errors[0].text.splitlines()[0], "none"
    if any(m.severity == "warning" and "sorry" in m.text for m in msgs):
        return False, "a declaration uses `sorry`", "none"
    if KERNEL_BYPASS_RE.search(source):
        return False, "the source disables kernel checking (skipKernelTC)", "none"
    if not declarations:
        return False, "no declaration to prove (nothing was checked)", "none"
    native = False
    for d in declarations:
        if d not in axioms:
            return False, f"no `#print axioms` output for `{d}` (not compiled?)", "none"
        for a in axioms[d]:
            if a in STANDARD_AXIOMS:
                continue
            if NATIVE_AXIOM_RE.search(a):
                if not allow_native:
                    return False, (f"`{d}` uses the native_decide axiom `{a}` but native mode "
                                   "was not allowed"), "none"
                native = True
                continue
            return False, f"`{d}` depends on the non-standard axiom `{a}`", "none"
    return True, "", ("native" if native else "kernel")
