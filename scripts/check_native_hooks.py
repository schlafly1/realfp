#!/usr/bin/env python3
"""
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

CI check for every @[iv64_by ...] and @[implemented_by ...] hook in tracked
.lean files (excluding experimental/ and generated *Gen files).

Verifies:
  1. Every hook in the repository is listed in scripts/native_hooks.json
     (and no stale entries remain in the manifest).
  2. Every C hook lists one or more differential tests (file + test name),
     and every listed file and test identifier exists in the repository.
  3. Non-C hooks (pure_lean_opt, io_status, meta_tactic) carry an explicit
     justification (and any listed tests are also verified).
  4. Every underscore-prefixed binder in a hook's specification signature is
     accounted for in the manifest's ignored_args map.
"""

import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MANIFEST_PATH = ROOT / "scripts" / "native_hooks.json"

VALID_CATEGORIES = {"c_hook", "pure_lean_opt", "io_status", "meta_tactic"}
VALID_IGNORED_KINDS = {"c_ignores", "proof_carrying", "justified"}


def strip_lean_comments(lines):
    """Strip -- line comments and nested /- ... -/ block comments, preserving line count."""
    out = []
    depth = 0
    for raw in lines:
        buf = []
        i = 0
        n = len(raw)
        while i < n:
            if depth > 0:
                if i + 1 < n and raw[i] == "/" and raw[i + 1] == "-":
                    depth += 1
                    i += 2
                elif i + 1 < n and raw[i] == "-" and raw[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            else:
                if i + 1 < n and raw[i] == "-" and raw[i + 1] == "-":
                    break
                if i + 1 < n and raw[i] == "/" and raw[i + 1] == "-":
                    depth += 1
                    i += 2
                else:
                    buf.append(raw[i])
                    i += 1
        out.append("".join(buf))
    return out


def is_excluded(rel: str) -> bool:
    if rel.startswith("experimental/"):
        return True
    parts = rel.split("/")
    if any(p == "Gen" or p.endswith("Gen") for p in parts[:-1]):
        return True
    if parts[-1].endswith("Gen.lean"):
        return True
    return False


def scan_hooks():
    res = subprocess.run(
        ["git", "ls-files", "*.lean"],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    files = [f for f in res.stdout.splitlines() if f and not is_excluded(f)]
    found = {}

    attr_re = re.compile(r"@\[[^\]]*\b(iv64_by|implemented_by)\s+([^\]\s,]+)")
    attr_cmd_re = re.compile(
        r"^\s*attribute\s+\[\s*(iv64_by|implemented_by)\s+([^\]\s,]+)\s*\]\s+(\S+)"
    )
    def_re = re.compile(r"\b(?:def|opaque|abbrev)\s+([A-Za-z0-9_.']+)")
    binder_re = re.compile(r"[({\[]([^)}\]]+)[)}\]]")

    for rel in sorted(files):
        text = (ROOT / rel).read_text(encoding="utf-8")
        lines = strip_lean_comments(text.splitlines())
        for i, code in enumerate(lines):
            if not code.strip():
                continue
            m_cmd = attr_cmd_re.match(code)
            if m_cmd:
                kind, impl, def_name = m_cmd.group(1), m_cmd.group(2), m_cmd.group(3)
                key = f"{rel}::{def_name}"
                found[key] = {
                    "file": rel,
                    "line": i + 1,
                    "kind": kind,
                    "impl": impl,
                    "def_name": def_name,
                    "underscore_args": [],
                }
                continue

            m_attr = attr_re.search(code)
            if m_attr:
                kind, impl = m_attr.group(1), m_attr.group(2)
                decl = code
                for k in range(i + 1, min(i + 15, len(lines))):
                    if def_re.search(decl) and (":=" in decl or re.search(r"\bopaque\b", decl)):
                        break
                    decl += " " + lines[k].strip()
                m_def = def_re.search(decl)
                def_name = m_def.group(1) if m_def else f"UNKNOWN_L{i+1}"
                sig = decl.split(":=", 1)[0]
                uargs = []
                for bm in binder_re.finditer(sig):
                    lhs = bm.group(1).split(":", 1)[0].strip()
                    for tok in lhs.split():
                        if tok.startswith("_"):
                            uargs.append(tok)
                key = f"{rel}::{def_name}"
                found[key] = {
                    "file": rel,
                    "line": i + 1,
                    "kind": kind,
                    "impl": impl,
                    "def_name": def_name,
                    "underscore_args": uargs,
                }
    return found


def verify_test_exists(file_cache, rel_file: str, test_name: str) -> bool:
    if rel_file not in file_cache:
        p = ROOT / rel_file
        if not p.is_file():
            return False
        file_cache[rel_file] = p.read_text(encoding="utf-8")
    text = file_cache[rel_file]
    pat = re.compile(
        r"\b(?:def|theorem|lemma|abbrev)\s+" + re.escape(test_name) + r"\b"
    )
    return bool(pat.search(text))


def main() -> int:
    if not MANIFEST_PATH.is_file():
        print(f"ERROR: manifest not found: {MANIFEST_PATH}", file=sys.stderr)
        return 1

    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    hooks_manifest = manifest.get("hooks", {})
    found = scan_hooks()

    errors = []
    file_cache = {}
    counts = {c: 0 for c in VALID_CATEGORIES}
    tests_verified = 0
    ignored_verified = 0

    for key, info in sorted(found.items()):
        if key not in hooks_manifest:
            errors.append(
                f"UNLISTED HOOK: {key} ({info['file']}:{info['line']} @[{info['kind']} {info['impl']}])"
            )
            continue
        entry = hooks_manifest[key]
        cat = entry.get("category")
        if cat not in VALID_CATEGORIES:
            errors.append(f"{key}: invalid category {cat!r}")
            continue
        counts[cat] += 1

        if entry.get("kind") != info["kind"]:
            errors.append(f"{key}: manifest kind {entry.get('kind')!r} != code kind {info['kind']!r}")

        tests = entry.get("tests", [])
        if cat == "c_hook":
            if not tests:
                errors.append(f"{key}: c_hook must list at least one differential test")
            for t in tests:
                tf, tn = t.get("file", ""), t.get("test", "")
                if not tf or not tn or tn == "MISSING":
                    errors.append(f"{key}: invalid or MISSING test entry {t!r}")
                elif not verify_test_exists(file_cache, tf, tn):
                    errors.append(f"{key}: test {tn!r} not found in {tf!r}")
                else:
                    tests_verified += 1
        else:
            if not entry.get("justification"):
                errors.append(f"{key}: category {cat} requires a non-empty justification")
            for t in tests:
                tf, tn = t.get("file", ""), t.get("test", "")
                if not verify_test_exists(file_cache, tf, tn):
                    errors.append(f"{key}: test {tn!r} not found in {tf!r}")
                else:
                    tests_verified += 1

        ignored_map = entry.get("ignored_args", {})
        for arg in info["underscore_args"]:
            if arg not in ignored_map:
                errors.append(
                    f"{key}: underscore-prefixed arg {arg!r} not documented in ignored_args"
                )
            else:
                ia = ignored_map[arg]
                if ia.get("kind") not in VALID_IGNORED_KINDS or not ia.get("note"):
                    errors.append(
                        f"{key}: invalid ignored_args entry for {arg!r}: {ia!r}"
                    )
                else:
                    ignored_verified += 1

    for key in sorted(hooks_manifest):
        if key not in found:
            errors.append(f"STALE MANIFEST ENTRY (not found in code): {key}")

    if errors:
        print(f"check_native_hooks: FAILED with {len(errors)} error(s):", file=sys.stderr)
        for e in errors:
            print(f"  - {e}", file=sys.stderr)
        return 1

    print(
        f"check_native_hooks: PASS — {len(found)} hooks verified "
        f"(c_hook={counts['c_hook']}, pure_lean_opt={counts['pure_lean_opt']}, "
        f"io_status={counts['io_status']}, meta_tactic={counts['meta_tactic']}; "
        f"{tests_verified} test refs, {ignored_verified} ignored-arg entries)."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
