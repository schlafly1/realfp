"""Tests for realfp.fpformat (same expected strings as Lean's Tests/FloatFormatTest.lean)."""

import math
import random
import struct
from decimal import Decimal
from fractions import Fraction

import pytest

from realfp import fpformat as F


def bits(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def fbits(b):
    return struct.unpack("<d", struct.pack("<Q", b))[0]


INF = float("inf")

FIXED = [
    # x, hex (C), hex (Python), shortest, exact17, dec17
    (1.0, "0x1p+0", "0x1.0000000000000p+0", "1", "1", "1"),
    (1.25, "0x1.4p+0", "0x1.4000000000000p+0", "1.25", "1.25", "1.25"),
    (-0.1, "-0x1.999999999999ap-4", "-0x1.999999999999ap-4", "-0.1", None, "-0.10000000000000001"),
    (0.0, "0x0p+0", "0x0.0p+0", "0", "0", "0"),
    (-0.0, "-0x0p+0", "-0x0.0p+0", "-0", "-0", "-0"),
    (5e-324, "0x0.0000000000001p-1022", "0x0.0000000000001p-1022", "5e-324", None,
     "4.9406564584124654e-324"),
    (1e23, "0x1.52d02c7e14af6p+76", "0x1.52d02c7e14af6p+76", "1e23", None, "9.9999999999999992e22"),
    (1e22, "0x1.0f0cf064dd592p+73", "0x1.0f0cf064dd592p+73", "1e22", "1e22", "1e22"),
    (100.0, "0x1.9p+6", "0x1.9000000000000p+6", "100", "100", "100"),
    (0.00001, "0x1.4f8b588e368f1p-17", "0x1.4f8b588e368f1p-17", "0.00001", None,
     "0.000010000000000000001"),
    (1e-6, "0x1.0c6f7a0b5ed8dp-20", "0x1.0c6f7a0b5ed8dp-20", "1e-6", None, "9.9999999999999995e-7"),
    (INF, "inf", "inf", "inf", None, "inf"),
    (-INF, "-inf", "-inf", "-inf", None, "-inf"),
]


@pytest.mark.parametrize("x,hc,hp,sh,ex,d17", FIXED)
def test_fixed(x, hc, hp, sh, ex, d17):
    assert F.hex_of_float(x) == hc
    assert F.hex_of_float(x, pad=True) == hp
    assert F.shortest(x) == sh
    assert F.exact_decimal(x) == ex
    assert F.dec17(x) == d17


def test_nan():
    nan = float("nan")
    assert F.hex_of_float(nan) == "NaN" and F.shortest(nan) == "NaN" and F.dec17(nan) == "NaN"
    assert F.exact_decimal(nan) is None
    assert math.isnan(F.parse_float("NaN"))


def test_exact_or_and_format():
    assert F.exact_or(0.1) == "0.10000000000000001"
    assert F.exact_or(0.1, 17, "shortest") == "0.1"
    assert F.exact_or(0.1, 17, "hex") == "0x1.999999999999ap-4"
    assert F.exact_decimal(0.1, 55) == "0.1000000000000000055511151231257827021181583404541015625"
    assert F.exact_decimal(1e23, 24) == "9.9999999999999991611392e22"
    assert [F.format_float(3.0, f) for f in ("dec17", "shortest", "exact", "hex", "hexpad")] == [
        "3", "3", "3", "0x1.8p+1", "0x1.8000000000000p+1"]


def test_random_roundtrip():
    rng = random.Random(1)
    for _ in range(5000):
        b = rng.getrandbits(64)
        x = fbits(b)
        if math.isnan(x):
            continue
        assert bits(F.parse_hex(F.hex_of_float(x))) == b
        assert bits(F.parse_float(F.hex_of_float(x, pad=True))) == b
        assert bits(F.parse_float(F.shortest(x))) == b
        assert bits(F.parse_float(F.dec17(x))) == b
        if not math.isinf(x):
            e = F.exact_decimal(x, 800)
            assert e is not None and Fraction(Decimal(e)) == Fraction(x)
            assert len(F.shortest(x).lstrip("-").replace(".", "").split("e")[0].strip("0")) <= 17
