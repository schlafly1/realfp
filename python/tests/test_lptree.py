"""realfp.lptree: interval split trees with extra rows (docs/LP.md "Split trees with extra rows").
Python only."""
import pytest

from realfp import _search
from realfp import lp as rl
from realfp import lptree
from realfp.project import RealfpError

pytestmark = pytest.mark.skipif(_search.find_script("ilptree") is None,
                                reason="needs a realfp checkout (lp/)")

SQ = """realfp-lp-data 1
vars 2
boxall 0 1
row le -3/2 0:-1 1:-1
"""

SPEC = {"a": {"0": "1"}, "t": "1/2", "rowsL": ["le 3/4 1:1"], "rowsR": ["le 2/5 1:1"]}


def test_itree_roundtrip(tmp_path):
    d = rl.read_data(SQ)                     # the package's LPData is accepted
    T = lptree.itree_certificate(d, SPEC, duals={"L": [1, 1, 1]})
    hows = [lf.how for _, lf in lptree.leaf_paths(T)]
    assert hows == ["dual", "farkas"]
    ok, bs = lptree.check_itree(SQ, T)
    assert ok and all(b < 0 for b in bs)
    p = lptree.write_itree(tmp_path / "sq.ilpt", T)
    txt = open(p).read()
    assert txt.startswith("realfp-ilpt-cert 1\nsplitrows 1/2 0:1\nrowL le 3/4 1:1\nrowR le 2/5 1:1\n")
    assert lptree.itree_text(lptree.read_itree(p)) == txt
    assert lptree.check_itree(d, txt)[0]


def test_itree_rejects():
    with pytest.raises(RealfpError):
        lptree.itree_certificate(SQ, dict(SPEC, rowsR=["le 3/5 1:1"]))
    assert lptree.parse_row("le [0.39,0.4] 1:[1,1.01]").eq is False
