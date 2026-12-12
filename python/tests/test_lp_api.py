"""In-process LP infeasibility API (`realfp.lp.farkas`, `check_inf`, `certify_inf`, `batch_inf`,
`write_cert(s)`, `read_data(_many)`) and `realfp lp-batch` (docs/LP.md "Python API").
Python only (the stdlib simplex is used without scipy)."""
import math

import pytest

import realfp
from realfp import _search
from realfp import lp as rl
from realfp.project import RealfpError

pytestmark = pytest.mark.skipif(_search.find_script("lp") is None, reason="needs a realfp checkout (lp/)")

TRI = """realfp-lp-data 1
vars 2
boxall 0 1
row le 1 0:1 1:2
row le 1 0:2 1:1
row le -0.9 0:-1 1:-1
"""

PI_IV = """realfp-lp-data 1
vars 1
box 0 0 10
row le -7 0:[-3.141593,-3.141592]
row le 2 0:1
"""


def test_farkas_check_roundtrip(tmp_path):
    d = rl.read_data(TRI)
    y = rl.farkas(d)
    b = rl.check_inf(d, y)
    assert b < 0
    p = rl.write_cert(tmp_path / "tri.cert", y, b)
    assert rl.read_cert(p) == y
    assert open(p).read().startswith("realfp-lpf-cert 1\nsense inf\nbound ")
    # wrong size or sign: no bound
    assert math.isinf(rl.check_inf(d, y[:-1]))
    assert math.isinf(rl.check_inf(d, [-1.0, 0.0, 0.0]))


def test_lp_object_and_path(tmp_path):
    lp = realfp.LP(c=[0, 0], A_ub=[[1, 2], [2, 1], [-1, -1]], b_ub=[1, 1, -0.9], bounds=(0, 1))
    assert rl.check_inf(lp, rl.farkas(lp)) < 0
    f = tmp_path / "tri.lp"
    f.write_text(TRI)
    assert rl.check_inf(str(f), rl.farkas(str(f))) < 0


def test_certify_inf_cleans_or_falls_back():
    d = rl.read_data(TRI)
    good = [1 / 3, 1 / 3, 1.0]
    y, b = rl.certify_inf(d, [1 / 3, 1 / 3, 1.0, 5.0])          # extra entry dropped
    assert y == good and b < 0
    y, b = rl.certify_inf(d, [1 / 3, 1 / 3, 1.0 + 1e-17])
    assert b < 0
    assert rl.clean_dual(d, [-1e-9, float("nan")]) == [0.0, 0.0, 0.0]
    y, b = rl.certify_inf(d, [0.0, 0.0, 0.0])                   # useless dual: tool's own solve
    assert b < 0 and any(y)


def test_certify_inf_return_info():
    d = rl.read_data(TRI)
    # default result unchanged: a pair
    assert len(rl.certify_inf(d, [1 / 3, 1 / 3, 1.0])) == 2
    # the caller's dual is accepted
    y, b, info = rl.certify_inf(d, [1 / 3, 1 / 3, 1.0], return_info=True)
    assert info.path == "user" and info.used_user_dual and info.bound == b == info.user_bound < 0
    assert info.cleaned == 0 and info.solver is None
    # accepted after cleaning: an extra entry is dropped, a negative entry on a <= row is zeroed
    y, b, info = rl.certify_inf(d, [1 / 3, 1 / 3, 1.0, 5.0], return_info=True)
    assert info.path == "user" and info.cleaned == 1
    y, b, info = rl.certify_inf(d, [1 / 3, 1 / 3, 1.0, ], return_info=True)
    assert info.cleaned == 0
    # no dual: the tool's own Farkas vector
    y, b, info = rl.certify_inf(d, return_info=True, solver="simplex")
    assert info.path == "farkas" and not info.used_user_dual and info.user_bound is None
    assert info.solver == "simplex" and b < 0 and info.bound == b
    # a useless dual: fall back to Farkas, and say why
    y, b, info = rl.certify_inf(d, [0.0, 0.0, 0.0], return_info=True)
    assert info.path == "farkas_fallback" and b < 0 and not info.user_bound < 0
    assert info.cleaned == 0
    y, b, info = rl.certify_inf(d, [-1.0, float("nan"), 0.0], return_info=True)   # cleaning zeroes both
    assert info.path == "farkas_fallback" and info.cleaned == 2


def test_batch_inf_return_info(tmp_path):
    two = [TRI, PI_IV]
    ys, bs, infos = rl.batch_inf(two, return_info=True)
    assert [i.path for i in infos] == ["farkas", "farkas"] and len(rl.batch_inf(two)) == 2
    assert rl.path_counts(infos) == {"farkas": 2}
    ys, bs, infos = rl.batch_inf(two, duals=[ys[0], [0.0]], return_info=True)
    assert [i.path for i in infos] == ["user", "farkas_fallback"]
    assert rl.path_counts(infos) == {"user": 1, "farkas_fallback": 1}


def test_cli_lp_batch_reports_paths(tmp_path, capsys):
    from realfp.cli import main
    f = tmp_path / "two.lps"
    f.write_text(TRI + PI_IV)
    out = tmp_path / "two.certs"
    assert main(["lp-batch", str(f), "-o", str(out)]) == 0
    assert "certificates from" not in capsys.readouterr().err        # no duals: no path summary
    assert main(["lp-batch", str(f), "-o", str(tmp_path / "again.certs"), "--duals", str(out)]) == 0
    assert "certificates from: user 2" in capsys.readouterr().err


def test_feasible_raises():
    with pytest.raises(RealfpError):
        rl.farkas(TRI.replace("-0.9", "-0.5"))


def test_interval_data():
    d = rl.read_data(PI_IV)
    y = rl.farkas(d)
    assert rl.check_inf(d, y) < 0
    wide = rl.read_data(PI_IV.replace("[-3.141593,-3.141592]", "[-3.6,-3.4]"))
    assert not rl.check_inf(wide, y) < 0


def test_batch(tmp_path):
    f = tmp_path / "two.lps"
    f.write_text(TRI + PI_IV)
    ds = rl.read_data_many(str(f))
    assert len(ds) == 2
    ys, bs = rl.batch_inf(str(f))
    assert all(b < 0 for b in bs)
    c = rl.write_certs(tmp_path / "two.certs", ys, bs)
    assert rl.read_certs(c) == ys
    with pytest.raises(RealfpError, match="LP 1"):
        rl.batch_inf([TRI, TRI.replace("-0.9", "-0.5")])


def test_cli_lp_batch(tmp_path):
    from realfp.cli import main
    f = tmp_path / "two.lps"
    f.write_text(TRI + PI_IV)
    out = tmp_path / "two.certs"
    assert main(["lp-batch", str(f), "-o", str(out)]) == 0
    assert len(rl.read_certs(out)) == 2
    assert main(["lp-batch", str(f), "--out-dir", str(tmp_path / "c"), "--duals", str(out)]) == 0
    assert sorted(p.name for p in (tmp_path / "c").iterdir()) == ["two_0.cert", "two_1.cert"]
