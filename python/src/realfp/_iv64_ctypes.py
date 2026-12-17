"""ctypes fallback: directed kernels from a shared library built from c/interval64.c.

Build one (Linux / macOS; the flags matter, never use -ffast-math)::

    cc -O2 -shared -fPIC -ffp-contract=off -frounding-math -fno-math-errno \
       -Ic c/interval64.c -o librealfp_iv64.so -lm        # add -mavx512f for AVX-512

and point ``REALFP_IV64_LIB`` at it, or drop it next to this file.  The library's
``iv64_dir_*`` functions are Lean's backend, so results equal Lean's
``native_decide`` / ``#eval`` arithmetic.  Each scalar call pays ctypes overhead
(about a microsecond); the C extension realfp._iv64 is much faster.
"""
from __future__ import annotations

import ctypes
import glob
import os
import sys

from . import _iv64_py

_NAMES = ("librealfp_iv64.so", "librealfp_iv64.dylib", "realfp_iv64.dll", "librealfp_iv64.dll")


def find_library():
    """Path of the shared library to use, or None."""
    env = os.environ.get("REALFP_IV64_LIB")
    if env:
        return env
    here = os.path.dirname(os.path.abspath(__file__))
    for n in _NAMES:
        p = os.path.join(here, n)
        if os.path.isfile(p):
            return p
    return None


def _fegetround_is_nearest():
    try:
        if sys.platform == "win32":
            lib = ctypes.CDLL("ucrtbase")
        else:
            lib = ctypes.CDLL(None)
        f = lib.fegetround
        f.restype = ctypes.c_int
        mode = f()
    except (OSError, AttributeError):
        return True
    return mode == 0  # FE_TONEAREST is 0 on x86, x86_64, AArch64 and MSVC


def load(path=None):
    """Load the library and build the realfp._iv64-compatible namespace."""
    path = path or find_library()
    if not path:
        raise ImportError("no realfp shared library found (set REALFP_IV64_LIB)")
    lib = ctypes.CDLL(path)
    D = ctypes.c_double

    def bind(name, nargs):
        f = getattr(lib, name)
        f.restype = D
        f.argtypes = [D] * nargs
        return f

    fns = {}
    for op in ("add", "sub", "mul", "div"):
        fns[op] = (bind(f"iv64_dir_{op}_down", 2), bind(f"iv64_dir_{op}_up", 2))
    sq = (bind("iv64_dir_sqrt_down", 1), bind("iv64_dir_sqrt_up", 1))
    lib.iv64_backend_id.restype = ctypes.c_uint8
    lean_backend = "avx512" if lib.iv64_backend_id() == 0 else "rn+err"

    class P:
        pass

    for op, (dn, up) in fns.items():
        setattr(P, op, staticmethod(lambda a, b, u, dn=dn, upf=up: upf(a, b) if u else dn(a, b)))
    P.sqrt = staticmethod(lambda a, u: sq[1](a) if u else sq[0](a))
    ns = _iv64_py.make(P, "ctypes:" + lean_backend, _fegetround_is_nearest)
    ns.library_path = path
    return ns
