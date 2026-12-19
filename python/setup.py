"""Build script for the optional C extension realfp._iv64 (realfp.Interval64 kernels).

All package metadata lives in pyproject.toml; this file only declares the extension.

* The extension is portable C11 (no __int128) and is compiled without FP
  contraction or fast-math: GCC/Clang get -ffp-contract=off -frounding-math
  -fno-math-errno, MSVC gets /fp:precise (plus #pragma fp_contract(off) and
  fenv_access(on) in the source).
* It is optional: if it fails to build, realfp still installs and
  realfp.Interval64 falls back to ctypes or exact pure Python (realfp.backend()
  says which).  Set REALFP_REQUIRE_EXT=1 to make a build failure fatal (wheels / CI).
* REALFP_AVX512=1 compiles the AVX-512 embedded-rounding kernels in (x86_64 only;
  the wheel then needs an AVX-512 CPU).  Default: the portable RN + exact-error
  kernels, which are bit-identical.
* The kernel header is vendored as src/realfp/_csrc/iv64_rnerr.h so that an sdist
  is self-contained; in a repository checkout it is refreshed from ../c/.
"""
import os
import shutil
import sys

from setuptools import Extension, setup
from setuptools.command.build_ext import build_ext

HERE = os.path.dirname(os.path.abspath(__file__))
HEADERS = ("iv64_rnerr.h", "iv64_predicates.h")


def _sync_headers():
    for name in HEADERS:
        vendored = os.path.join(HERE, "src", "realfp", "_csrc", name)
        upstream = os.path.join(HERE, "..", "c", name)
        if os.path.isfile(upstream):
            with open(upstream, "rb") as f:
                up = f.read()
            cur = None
            if os.path.isfile(vendored):
                with open(vendored, "rb") as f:
                    cur = f.read()
            if cur != up:
                os.makedirs(os.path.dirname(vendored), exist_ok=True)
                shutil.copyfile(upstream, vendored)


_sync_headers()
REQUIRE = os.environ.get("REALFP_REQUIRE_EXT", "") not in ("", "0")
AVX512 = os.environ.get("REALFP_AVX512", "") not in ("", "0")


class BuildExt(build_ext):
    def build_extensions(self):
        ct = self.compiler.compiler_type
        for ext in self.extensions:
            if ct == "msvc":
                ext.extra_compile_args = ["/O2", "/fp:precise", "/W3"]
                if AVX512:
                    ext.extra_compile_args.append("/arch:AVX512")
            else:
                ext.extra_compile_args = ["-std=c11", "-O2", "-ffp-contract=off", "-fno-math-errno",
                                          "-frounding-math", "-fno-fast-math"]
                if AVX512:
                    ext.extra_compile_args += ["-mavx512f", "-mavx512vl"]
                if sys.platform != "darwin":
                    ext.extra_link_args = ["-lm"]
        super().build_extensions()


ext = Extension(
    "realfp._iv64",
    sources=["src/realfp/_iv64module.c"],
    include_dirs=["src/realfp"],
    depends=["src/realfp/_csrc/iv64_rnerr.h", "src/realfp/_csrc/iv64_predicates.h"],
    optional=not REQUIRE,
)

setup(ext_modules=[ext], cmdclass={"build_ext": BuildExt})
