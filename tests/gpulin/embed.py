#!/usr/bin/env python3
"""Write iv64_gpu_embed.h (the NVRTC sources as C strings) for the standalone GPU bench.
The Lake build generates the same file itself (lakefile.lean, target iv64_gpu_embed)."""
import sys, os
c = sys.argv[1]; out = sys.argv[2]
def lit(s):
    return "\n".join('"' + l.replace('\\', '\\\\').replace('"', '\\"') + '\\n"' for l in s.split("\n"))
parts = [("IV64G_SRC_PRELUDE", "iv64_gpu_prelude.h"), ("IV64G_SRC_I128", "interval128.h"),
         ("IV64G_SRC_MATRIX", "iv64_matrix.h"), ("IV64G_SRC_KERNELS", "iv64_gpu_kernels.cuh")]
with open(out, "w") as f:
    f.write("/* generated: NVRTC sources for c/iv64_gpu.c */\n")
    for name, fn in parts:
        f.write("static const char %s[] =\n%s;\n" % (name, lit(open(os.path.join(c, fn)).read())))
