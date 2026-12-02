"""A generated Lean file and how to run it.  Emitters in this package return a
:class:`LeanFile`; :meth:`LeanFile.prove` writes it into a project, runs Lean and returns a
:class:`~realfp.result.Result`."""
from __future__ import annotations

import os
from dataclasses import dataclass, field
from pathlib import Path
from typing import List, Optional

from .project import Project, RealfpError
from .result import Result

_default: Optional[Project] = None


def set_default_project(project: Optional[Project]) -> None:
    """Project used by functions called without ``project=``."""
    global _default
    _default = project


def default_project() -> Project:
    """The default project: the one set by :func:`set_default_project`, else ``$REALFP_PROJECT``,
    else a project found by searching upwards from the current directory."""
    global _default
    if _default is None:
        _default = Project.find()
    return _default


@dataclass
class LeanFile:
    """Generated Lean source plus what must be true of it for ``proved``.

    Attributes:
        name: file stem (and namespace suffix).
        source: the complete Lean source (without the ``#print axioms`` lines).
        declarations: fully qualified theorem names whose axioms are printed and judged.
        native: the proof uses ``native_decide`` (trusts the Lean compiler), so the native axiom
            is accepted in the judgement and reported as ``Result.trust == "native"``.
        statement: the statement(s) proved, as readable text (also in the Lean file).
        meta: untrusted side information (Python-side estimates, certificate sizes, ...).
    """
    name: str
    source: str
    declarations: List[str]
    native: bool = False
    statement: str = ""
    meta: dict = field(default_factory=dict)

    def write(self, path: os.PathLike) -> Path:
        p = Path(path)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(self.source, encoding="utf-8", newline="\n")
        return p

    def prove(self, project: Optional[Project] = None, timeout: Optional[float] = None) -> Result:
        """Run Lean on the file.  ``Result.proved`` is True only under the rule in
        :mod:`realfp.result`."""
        proj = project or default_project()
        r = proj.check(self.source, self.declarations, name=self.name,
                       allow_native=self.native, timeout=timeout)
        r.statement = self.statement if hasattr(r, "statement") else None
        return r


def need_mathlib(project: Project) -> None:
    if project.kind != "mathlib":
        raise RealfpError("this emitter needs a project that depends on realfp_mathlib "
                          "(the real-number statements live in the Mathlib layer)")
