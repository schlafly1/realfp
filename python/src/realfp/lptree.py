"""Interval split trees with extra rows (docs/LP.md "Split trees with extra rows"): the in-process
API of ``lp/realfp_ilptree.py``.

A tree proves that a box-bounded interval LP has no point in the user's model: ``split`` nodes cover
``a·x <= t | a·x >= t``; ``splitrows`` nodes also add case-specific interval rows to each child (the
Lean theorem ``IntLP.not_exists_of_checkITree_on`` asks the user to prove them). The tool finds
the leaf Farkas vectors (the caller's dual when it checks, else HiGHS / the stdlib simplex on the
midpoint data, re-checked in outward-rounded interval arithmetic) and writes the
``realfp-ilpt-cert 1`` certificate.

    from realfp import lp, lptree
    d = lp.read_data("root.lp")
    T = lptree.itree_certificate(d, {"a": {"0": "1"}, "t": "1/2",
                                     "rowsL": ["le 3/4 1:1"], "rowsR": ["le 2/5 1:1"]})
    lptree.write_itree("root.ilpt", T)
"""
from typing import List, Optional, Tuple

from ._search import load_tool
from .project import Project, RealfpError


def _tool(project: Optional[Project] = None):
    load_tool("lp", project)            # the ilptree tool then shares its LPData class
    return load_tool("ilptree", project)


def _data(lp, project=None):
    t = _tool(project)
    if isinstance(lp, t.rl.LPData):
        return lp
    if hasattr(lp, "to_text"):
        lp = lp.to_text()
    return t.rl.read_data(lp)


def parse_row(s, project: Optional[Project] = None):
    """An extra interval row from ``"le|eq RHS j:COEF ..."`` (numbers or ``[lo,hi]`` tokens)."""
    return _tool(project).parse_row(s)


def itree_certificate(lp, spec, duals=None, solver: str = "auto",
                      project: Optional[Project] = None):
    """Fill the leaves of a tree (a JSON-like spec or the tool's Leaf/Split/SplitRows). ``duals``:
    caller duals in leaf preorder (a list) or by leaf path (a dict: ``"L"``, ``"LR"``, ...). Each
    leaf records ``how`` (``"dual"`` or ``"farkas"``) and its checked ``bound``."""
    t = _tool(project)
    try:
        return t.tree_certificate(_data(lp, project), spec, duals, solver)
    except (t.rl.NoCertificate, t.rl.SimplexFail) as e:
        raise RealfpError(f"no split-tree certificate: {e}") from None


def check_itree(lp, tree, project: Optional[Project] = None) -> Tuple[bool, List[float]]:
    """``(ok, leaf bounds in preorder)``: the Python pre-check of Lean's ``checkITree``."""
    t = _tool(project)
    T = t.parse_itree(tree) if isinstance(tree, str) else tree
    return t.check_itree(_data(lp, project), T)


def itree_text(tree, project: Optional[Project] = None) -> str:
    return _tool(project).itree_text(tree)


def write_itree(path, tree, project: Optional[Project] = None) -> str:
    """Write the ``realfp-ilpt-cert 1`` certificate; returns the path."""
    return _tool(project).write_itree(path, tree)


def read_itree(src, project: Optional[Project] = None):
    """A tree from a path, an open file or the certificate text."""
    return _tool(project).parse_itree(src)


def leaf_paths(tree, project: Optional[Project] = None):
    """``[(path, Leaf)]`` in preorder (``Leaf.y``, ``Leaf.how``, ``Leaf.bound``)."""
    return _tool(project).leaf_paths(tree)
