#!/usr/bin/env bash
# Build realfp-grid (docs/GPU.md). With CUDA (nvcc on PATH or in $CUDA/bin) it includes the GPU
# engine; otherwise, or with NOGPU=1, the CPU engine only. Output: grid/build/realfp-grid.
set -euo pipefail
cd "$(dirname "$0")"
CXX=${CXX:-c++}
CUDA=${CUDA:-${CUDA_HOME:-/usr/local/cuda}}
ARCH=${ARCH:-native}
mkdir -p build
CFL="-O2 -std=c++17 -ffp-contract=off -fno-math-errno -pthread"
NVCC=""
if [ -z "${NOGPU:-}" ]; then
  if command -v nvcc >/dev/null 2>&1; then NVCC=$(command -v nvcc)
  elif [ -x "$CUDA/bin/nvcc" ]; then NVCC="$CUDA/bin/nvcc"; fi
fi
"$CXX" $CFL -c src/problem.cpp -o build/problem.o
"$CXX" $CFL -c src/cpu.cpp -o build/cpu.o
"$CXX" $CFL -c src/main.cpp -o build/main.o
"$CXX" $CFL -c src/disj.cpp -o build/disj.o
"$CXX" $CFL -c src/persist.cpp -o build/persist.o
"$CXX" $CFL -c src/verify.cpp -o build/verify.o
"$CXX" $CFL -c src/campaign.cpp -o build/campaign.o
if [ -n "$NVCC" ]; then
  CUDADIR=$(dirname "$(dirname "$NVCC")")
  if [ -d "$CUDADIR/lib64" ]; then CUDA_TKLIB="$CUDADIR/lib64"
  elif [ -d "$CUDADIR/lib" ]; then CUDA_TKLIB="$CUDADIR/lib"
  else CUDA_TKLIB="$CUDADIR/lib64"; fi
  { echo 'static const char *RFG_OPS_HPP = R"RFG('; cat src/ops.hpp; echo ')RFG";'
    echo 'static const char *RFG_POL_HPP = R"RFG('; cat src/gpu_pol.hpp; echo ')RFG";'; } > build/embed.h
  # no fused multiply-add, IEEE division and square root: the directed-rounding intrinsics
  # (__dadd_rd ...) are exact regardless, but plain operations (midpoints) must round like the checker
  "$NVCC" -O3 -std=c++17 -arch="$ARCH" -fmad=false -ftz=false -prec-div=true -prec-sqrt=true \
    -Ibuild -c src/gpu.cu -o build/gpu.o
  # libcuda (the driver API) is often not in the toolkit's lib64. On WSL it lives in
  # /usr/lib/wsl/lib, sometimes only as libcuda.so.1; the toolkit usually has a stubs/
  # copy that is enough to link but must not be used at run time. RFG_CUDA_LIBDIR overrides.
  find_libcuda_dir() {
    local d seen=":"
    local candidates=()
    [ -n "${RFG_CUDA_LIBDIR:-}" ] && candidates+=("$RFG_CUDA_LIBDIR")
    candidates+=(
      /usr/lib/wsl/lib
      "$CUDADIR/lib64" "$CUDADIR/lib"
      "$CUDA/lib64" "$CUDA/lib"
      /usr/local/cuda/lib64 /usr/local/cuda/lib
      /usr/lib/x86_64-linux-gnu /usr/lib/aarch64-linux-gnu
      /usr/lib64 /usr/lib
      "$CUDADIR/lib64/stubs" "$CUDADIR/lib/stubs"
      "$CUDA/lib64/stubs" "$CUDA/lib/stubs"
      /usr/local/cuda/lib64/stubs /usr/local/cuda/lib/stubs
    )
    for d in "${candidates[@]}"; do
      [ -n "$d" ] || continue
      case "$seen" in *":$d:"*) continue ;; esac
      seen="$seen$d:"
      if [ -e "$d/libcuda.so" ] || [ -e "$d/libcuda.so.1" ]; then
        printf '%s\n' "$d"
        return 0
      fi
    done
    return 1
  }
  if ! CUDALIBDIR=$(find_libcuda_dir); then
    echo "grid/build.sh: found nvcc but not libcuda.so or libcuda.so.1." >&2
    echo "  Set RFG_CUDA_LIBDIR to the directory that contains it (on WSL, often /usr/lib/wsl/lib)." >&2
    exit 1
  fi
  if [ -e "$CUDALIBDIR/libcuda.so" ]; then
    CUDA_LFLAG="-lcuda"
  else
    # WSL often ships only libcuda.so.1, which -lcuda does not find.
    CUDA_LFLAG="-l:libcuda.so.1"
  fi
  LFLAGS=(-L"$CUDA_TKLIB")
  [ "$CUDALIBDIR" = "$CUDA_TKLIB" ] || LFLAGS+=(-L"$CUDALIBDIR")
  RFLAGS=(-Wl,-rpath,"$CUDA_TKLIB")
  # Do not rpath a stubs directory: the stub has no real driver.
  case "$CUDALIBDIR" in
    */stubs) ;;
    "$CUDA_TKLIB") ;;
    *) RFLAGS+=(-Wl,-rpath,"$CUDALIBDIR") ;;
  esac
  "$CXX" -pthread build/main.o build/problem.o build/cpu.o build/disj.o build/persist.o build/verify.o build/campaign.o build/gpu.o \
    -o build/realfp-grid "${LFLAGS[@]}" -lcudart -lnvrtc $CUDA_LFLAG -lm "${RFLAGS[@]}"
  echo "built grid/build/realfp-grid (CPU + CUDA)"
else
  "$CXX" $CFL -c src/nogpu.cpp -o build/nogpu.o
  "$CXX" -pthread build/main.o build/problem.o build/cpu.o build/disj.o build/persist.o build/verify.o build/campaign.o build/nogpu.o -o build/realfp-grid -lm
  echo "built grid/build/realfp-grid (CPU only)"
fi
