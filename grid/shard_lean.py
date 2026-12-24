#!/usr/bin/env python3
"""Generate independent Lean shard modules and a combiner from a single monolithic `grid` certificate.

usage: shard_lean.py PROBLEM CERT OUTDIR MODULE
                     [--depth K] [--shards S | --ranges B:E,B:E,...]
                     [--check c|iv|lean] [--lean-txt PATH] [--inline-hex N]

  PROBLEM         a version-4 (`grid`) problem file (rotate or `splitrule widest`, optional `split ds`)
  CERT            a single monolithic `grid` certificate (`# realfp-grid certificate v4`)
  OUTDIR          directory for the generated Lean modules, inside a Lean library source tree
  MODULE          Lean module name of OUTDIR, e.g. RealFPGridExamples.ShardDemo
  --depth K       frontier depth K >= 0 (default 4): every node at depth K (and any non-split
                  node at depth < K) is one subtree unit 0 .. M-1 partitioning the whole box
  --shards S      partition the M subtrees into up to S size-balanced contiguous shards (default 4)
  --ranges SPEC   explicit comma-separated half-open slices covering [0, M), e.g. 0:4,4:10,10:16
  --check c|iv|lean
                  checker / trust tier (docs/TRUST_MODELS.md):
                    c    = C grid checker (`RealFP.Grid.leafOK` / `leafOKR`, default)
                    iv   = pure-Lean grid checker (`RealFP.Grid.VPure.leafOKRP`)
                    lean = pure-Lean grid checker + OUTDIR/Guard.lean (fails build unless
                           IV64_BACKEND=pure, i.e. Interval64.Directed.backendId () == 2)
  --lean-txt PATH path to the `as`/`bs`/`d` export file (default: PROBLEM + ".lean.txt")
  --inline-hex N  sub-certificates up to N hex digits are inline string literals in S###.lean;
                  longer ones go to OUTDIR/hex/ and are read via `grid_hex%` (default 4096)

Generated files (nothing here is trusted; Lean verifies both the top-tree cover and every shard):
  OUTDIR/Guard.lean   (only with --check lean) fails build unless IV64_BACKEND=pure
  OUTDIR/Problem.lean as, bs, d, env0, env0_eq (plus A, ws, valid for --check iv|lean)
  OUTDIR/Snnn.lean    independent shard checking its subtree slice [begin, end) via native_decide
  OUTDIR/Main.lean    imports all Snnn, proves `campaignLeaves [[topTree]] env0 = some ls` by rfl,
                      combines shard proofs via `all_append_of`, and exports `holds`
                      compatible with `interval_grid (use := MODULE.holds)`.

The shard modules S000.lean, S001.lean, ... import only MODULE.Problem and can be built in
parallel or on separate machines and combined on one machine (docs/grid-shards.md)."""
import hashlib
import os
import struct
import sys


def b2f(n):
    return struct.unpack("<d", struct.pack("<Q", n))[0]


def f2b(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def midF(lo, hi):
    return lo * 0.5 + hi * 0.5


def die(m):
    sys.exit("shard_lean.py: " + m)


def width_of(n):
    w = 0
    if n <= 1:
        return 0
    n -= 1
    while n:
        w += 1
        n >>= 1
    return w


def fnv1a_64(data: bytes) -> int:
    h = 14695981039346656037
    mask = (1 << 64) - 1
    for b in data:
        h ^= b
        h = (h * 1099511628211) & mask
    return h


def split_var(d, l, env, sr=0):
    i0 = l % d
    if sr == 1:
        best, bw = None, 0.0
        for t in range(d):
            q = (i0 + t) % d
            lo, hi = b2f(env[q][0]), b2f(env[q][1])
            if lo < hi:
                w = hi - lo
                if best is None or bw < w:
                    best, bw = q, w
        return i0 if best is None else best
    for t in range(d):
        q = (i0 + t) % d
        if b2f(env[q][0]) < b2f(env[q][1]):
            return q
    return i0


def problem_head(toks):
    if len(toks) < 4 or toks[:2] != ["realfp-grid-problem", "4"] or toks[2] != "d":
        die("not a version-4 (`grid`) problem file")
    n = int(toks[3])
    i = 4
    d = n
    sr = 0
    while i < len(toks) and toks[i] in ("split", "splitrule"):
        if toks[i] == "split":
            d = int(toks[i + 1])
            i += 2
        elif toks[i] == "splitrule":
            if toks[i + 1] not in ("rotate", "widest"):
                die("bad splitrule in problem file")
            sr = 1 if toks[i + 1] == "widest" else 0
            i += 2
    box = []
    for _ in range(n):
        if i + 2 >= len(toks) or toks[i] != "box":
            die("expected box line in problem file")
        box.append((int(toks[i + 1], 16), int(toks[i + 2], 16)))
        i += 3
    if i + 1 >= len(toks) or toks[i] != "atoms":
        die("expected atoms line in problem file")
    k = int(toks[i + 1])
    if k <= 0:
        die("invalid atom count in problem file")
    return n, d, sr, box, k


def child(env, i, m, upper):
    e = list(env)
    e[i] = (m, env[i][1]) if upper else (env[i][0], m)
    return e


def read_cert(cert_path, prob_fnv):
    raw = open(cert_path, "rb").read()
    marker = b"\n# sha256 "
    pos = raw.rfind(marker, 0, max(0, len(raw) - 1))
    if pos >= 0:
        body = raw[:pos + 1]
        trailer = raw[pos + len(marker):].strip().decode("ascii", errors="replace")
        if len(trailer) == 64:
            got = hashlib.sha256(body).hexdigest()
            if got != trailer:
                die(f"{cert_path}: SHA-256 trailer mismatch")
    lines = raw.decode("ascii", errors="replace").splitlines()
    kind = None
    fmt = 0
    fnv = None
    hex_toks = []
    for line in lines:
        if line.startswith("#"):
            if line.startswith("# realfp-grid certificate v"):
                kind = "cert"
                fmt = int(line.split("v", 1)[1].split()[0])
            elif line.startswith("# realfp-grid split certificate v"):
                kind = "split"
            elif line.startswith("# realfp-grid chunk v"):
                kind = "chunk"
            elif line.startswith("# problem fnv "):
                fnv = line[14:].strip()
        elif line.strip():
            hex_toks.extend(line.split())
    if kind != "cert" or fmt != 4:
        die(f"{cert_path}: expected a single version-4 (`grid`) certificate (got kind={kind!r}, fmt={fmt})")
    if fnv is not None:
        want = f"{prob_fnv:016x}"
        ok_fnv = (fnv == want)
        if not ok_fnv:
            mask = (1 << 64) - 1
            for suf in (b"mono true", b"mono false"):
                h = prob_fnv
                for b in suf:
                    h ^= b
                    h = (h * 1099511628211) & mask
                if fnv == f"{h:016x}":
                    ok_fnv = True
                    break
        if not ok_fnv:
            die(f"{cert_path}: problem fingerprint mismatch (cert {fnv}, problem {want})")
    if len(hex_toks) != 1:
        die(f"{cert_path}: expected a single hex certificate token, found {len(hex_toks)}")
    return hex_toks[0].lower()


class BitStream:
    """Bit reader over a hex string, matching realfp-grid HexIn."""

    def __init__(self, hex_str: str):
        self.s = hex_str
        self.n = len(hex_str)
        self.i = 0
        self.v = 0
        self.left = 0
        self.used = 0
        self.total_bits = 4 * self.n

    def bit(self) -> int:
        if self.left == 0:
            if self.i >= self.n:
                self.used += 1
                return 0
            c = self.s[self.i]
            self.i += 1
            o = ord(c)
            if 48 <= o <= 57:
                self.v = o - 48
            elif 97 <= o <= 102:
                self.v = o - 87
            elif 65 <= o <= 70:
                self.v = o - 55
            else:
                self.v = 0
            self.left = 4
        self.left -= 1
        self.used += 1
        return (self.v >> self.left) & 1

    def num(self, w: int) -> int:
        x = 0
        for _ in range(w):
            x = (x << 1) | self.bit()
        return x


def slice_bits_to_hex(hex_str: str, start_bit: int, end_bit: int) -> str:
    """Extract bits [start_bit, end_bit) from hex_str and return a 0-padded lowercase hex string."""
    nbits = end_bit - start_bit
    if nbits <= 0:
        return ""
    start_nib = start_bit // 4
    end_nib = (end_bit + 3) // 4
    chunk = hex_str[start_nib:end_nib]
    val = int(chunk, 16)
    trailing = end_nib * 4 - end_bit
    val >>= trailing
    val &= (1 << nbits) - 1
    pad = (-nbits) % 4
    val <<= pad
    out_nibs = (nbits + pad) // 4
    return f"{val:0{out_nibs}x}"


def skip_subtree_v4(bs: BitStream, wk: int, wd: int, k: int, ds: int, first_bit_zero: bool):
    """Advance bs past one format-4 subtree (root has act = -1)."""
    stk = [-1]
    first = True
    while stk:
        act = stk.pop()
        if first and first_bit_zero:
            b = 0
        else:
            b = bs.bit()
        first = False
        if b:
            stk.append(act)
            stk.append(act)
        else:
            b1 = bs.bit()
            b2 = bs.bit()
            j = act if act >= 0 else bs.num(wk)
            if j >= k:
                die(f"atom index {j} out of range (k={k}) at bit {bs.used}")
            if b1 and b2:
                i = bs.num(wd)
                _inc = bs.bit()
                if i >= ds:
                    die(f"monotonicity variable {i} out of range (ds={ds}) at bit {bs.used}")
                stk.append(j)


def decompose_frontier(hex_str: str, d: int, sr: int, box, k: int, depth: int):
    """Walk the format-4 certificate down to `depth`, returning (top_tree, subtrees).
    Each subtree is a dict: {idx, depth, env, start_bit, end_bit, bits, hex}."""
    wk = width_of(k)
    wd = width_of(d)
    bs = BitStream(hex_str)
    subtrees = []

    def go(l, env):
        if l == depth:
            idx = len(subtrees)
            start_bit = bs.used
            skip_subtree_v4(bs, wk, wd, k, d, False)
            end_bit = bs.used
            subtrees.append({
                "idx": idx,
                "depth": l,
                "env": env,
                "start_bit": start_bit,
                "end_bit": end_bit,
                "bits": end_bit - start_bit,
                "hex": slice_bits_to_hex(hex_str, start_bit, end_bit),
            })
            return ("L", idx)
        if bs.bit():
            i = split_var(d, l, env, sr)
            m = f2b(midF(b2f(env[i][0]), b2f(env[i][1])))
            left = go(l + 1, child(env, i, m, False))
            right = go(l + 1, child(env, i, m, True))
            return ("S", i, m, left, right)
        idx = len(subtrees)
        start_bit = bs.used - 1
        skip_subtree_v4(bs, wk, wd, k, d, True)
        end_bit = bs.used
        subtrees.append({
            "idx": idx,
            "depth": l,
            "env": env,
            "start_bit": start_bit,
            "end_bit": end_bit,
            "bits": end_bit - start_bit,
            "hex": slice_bits_to_hex(hex_str, start_bit, end_bit),
        })
        return ("L", idx)

    top = go(0, box)
    if bs.used > bs.total_bits:
        die(f"certificate truncated: needed {bs.used} bits, hex has {bs.total_bits}")
    return top, subtrees


def balance_shards(weights, num_shards):
    """Partition M items with positive weights into up to num_shards contiguous non-empty slices
    minimizing the maximum shard weight (painter partition)."""
    m = len(weights)
    if m == 0:
        die("certificate has 0 subtrees")
    s = min(num_shards, m)
    if s <= 1:
        return [(0, m)]
    lo = max(weights)
    hi = sum(weights)

    def can_pack(limit):
        count = 1
        cur = 0
        for w in weights:
            if cur + w > limit:
                count += 1
                cur = w
                if count > s:
                    return False
            else:
                cur += w
        return True

    while lo < hi:
        mid = (lo + hi) // 2
        if can_pack(mid):
            hi = mid
        else:
            lo = mid + 1
    limit = lo
    ranges = []
    start = 0
    while start < m:
        rem_shards = s - len(ranges)
        if rem_shards == 1:
            ranges.append((start, m))
            break
        cur = 0
        end = start
        max_end = m - (rem_shards - 1)
        while end < max_end and (end == start or cur + weights[end] <= limit):
            cur += weights[end]
            end += 1
        ranges.append((start, end))
        start = end
    return ranges


def parse_ranges(spec, m):
    parts = [p.strip() for p in spec.split(",") if p.strip()]
    if not parts:
        die("--ranges is empty")
    ranges = []
    prev = 0
    for p in parts:
        if ":" not in p:
            die(f"bad range {p!r} (expected B:E)")
        a, b = p.split(":", 1)
        try:
            bi, ei = int(a), int(b)
        except ValueError:
            die(f"bad integer in range {p!r}")
        if bi != prev:
            die(f"ranges must be contiguous starting at 0: expected {prev}, got {bi}")
        if bi >= ei or ei > m:
            die(f"invalid range {bi}:{ei} for M={m} subtrees")
        ranges.append((bi, ei))
        prev = ei
    if prev != m:
        die(f"ranges end at {prev}, expected {m}")
    return ranges


def main():
    args = sys.argv[1:]
    if len(args) < 4 or "-h" in args or "--help" in args:
        print(__doc__)
        sys.exit(0 if ("-h" in args or "--help" in args) else 2)

    prob_path, cert_path, outdir, module = args[:4]
    rest = args[4:]

    depth = 4
    num_shards = None
    ranges_spec = None
    chk = "c"
    lean_txt = prob_path + ".lean.txt"
    inline = 4096

    i = 0
    while i < len(rest):
        a = rest[i]
        if a == "--depth" and i + 1 < len(rest):
            try:
                depth = int(rest[i + 1])
            except ValueError:
                die("--depth needs an integer")
            if depth < 0:
                die("--depth must be >= 0")
            i += 2
        elif a == "--shards" and i + 1 < len(rest):
            try:
                num_shards = int(rest[i + 1])
            except ValueError:
                die("--shards needs an integer")
            if num_shards <= 0:
                die("--shards must be >= 1")
            i += 2
        elif a == "--ranges" and i + 1 < len(rest):
            ranges_spec = rest[i + 1]
            i += 2
        elif a == "--check" and i + 1 < len(rest):
            chk = rest[i + 1]
            if chk not in ("c", "iv", "lean"):
                die("--check needs c, iv or lean")
            i += 2
        elif a == "--lean-txt" and i + 1 < len(rest):
            lean_txt = rest[i + 1]
            i += 2
        elif a == "--inline-hex" and i + 1 < len(rest):
            try:
                inline = int(rest[i + 1])
            except ValueError:
                die("--inline-hex needs an integer")
            i += 2
        else:
            die(f"unknown or incomplete option {a!r}")

    if num_shards is not None and ranges_spec is not None:
        die("specify at most one of --shards and --ranges")
    if num_shards is None and ranges_spec is None:
        num_shards = 4

    pure = chk in ("iv", "lean")
    guard = (chk == "lean")

    if not os.path.exists(prob_path):
        die(f"{prob_path} not found")
    if not os.path.exists(cert_path):
        die(f"{cert_path} not found")
    if not os.path.exists(lean_txt):
        die(f"{lean_txt} missing (export the goal with interval_grid (export := ...) or pass --lean-txt)")

    prob_bytes = open(prob_path, "rb").read()
    prob_fnv = fnv1a_64(prob_bytes)
    toks = []
    for line in prob_bytes.decode("ascii", errors="replace").splitlines():
        if not line.startswith("#"):
            toks.extend(line.split())
    n, d, sr, box, k = problem_head(toks)

    src = {}
    for line in open(lean_txt):
        if line.startswith("--"):
            continue
        key, sep, val = line.partition(" : ")
        if sep:
            src[key.strip()] = val.strip()
    for req in ("as", "bs", "d"):
        if req not in src:
            die(f"{lean_txt}: missing {req!r}")
    if int(src["d"]) != d:
        die(f"{lean_txt}: d={src['d']} differs from problem split vars d={d}")

    cert_hex = read_cert(cert_path, prob_fnv)
    top_tree, subtrees = decompose_frontier(cert_hex, d, sr, box, k, depth)
    M = len(subtrees)

    if ranges_spec is not None:
        shard_ranges = parse_ranges(ranges_spec, M)
    else:
        shard_ranges = balance_shards([max(1, s["bits"]) for s in subtrees], num_shards)

    if pure:
        leafok = f"VPure.leafOKRP bs.length as A d {sr}"
        prove = f"VPure.proveCampaignRP as bs.length A ws valid bs d {sr}"
    else:
        leafok = "leafOK as d" if sr == 0 else f"leafOKR as d {sr}"
        prove = "proveCampaign as bs d" if sr == 0 else f"proveCampaignR as bs d {sr}"

    os.makedirs(outdir, exist_ok=True)
    gp = os.path.join(outdir, "Guard.lean")
    if guard:
        with open(gp, "w") as f:
            f.write(
                "import Interval64\n\n"
                "/-! Generated by grid/shard_lean.py --check lean: fails unless the interval backend is "
                "pure Lean (trust tier lean; build with IV64_BACKEND=pure). -/\n\n"
                "#eval show IO Unit from do\n"
                "  if (← Interval64.Directed.backendId ()) != 2 then\n"
                "    throw (IO.userError s!\"shard_lean.py --check lean: interval backend "
                "{← Interval64.Directed.backendName} is not pure Lean (set IV64_BACKEND=pure, or use --check iv)\")\n"
            )
    elif os.path.exists(gp):
        os.remove(gp)

    ns = module
    kenv = lambda env: "[" + ", ".join(f"⟨{lo}, {hi}⟩" for lo, hi in env) + "]"

    with open(os.path.join(outdir, "Problem.lean"), "w") as f:
        imp = "RealFPGridX.VPure" if pure else "RealFPGridNative"
        if guard:
            f.write(f"import {module}.Guard\n")
        f.write(
            f"import {imp}\n\n"
            f"/-! Generated by grid/shard_lean.py from {os.path.basename(os.path.abspath(cert_path))} "
            f"(depth {depth}, {M} subtrees in {len(shard_ranges)} shards, --check {chk}). -/\n\n"
        )
        f.write(f"open Interval64 Interval64.KF RealFP.Grid\n\nnamespace {ns}\n\n")
        f.write(f"def as : List GAtom := {src['as']}\n\n")
        f.write(f"def bs : List (Rat × Rat) := {src['bs']}\n\n")
        f.write(f"def d : Nat := {d}\n\n")
        f.write(f"def env0 : List KI := {kenv(box)}\n\n")
        f.write("theorem env0_eq : boxes bs = env0 := by decide +kernel\n\n")
        if pure:
            f.write("def A : Array WPure.AT := VPure.buildATs as bs.length\n\n")
            f.write("def ws : Array WV.TWit := VPure.genWitsV as bs.length A\n\n")
            f.write("theorem valid : VPure.validV as bs.length A ws = true := by\n  native_decide\n\n")
        f.write(f"end {ns}\n")

    width = 5 if len(shard_ranges) > 999 else 3
    snames = [f"S{si:0{width}d}" for si in range(len(shard_ranges))]
    sub_ref = {}
    hex_dir = os.path.join(outdir, "hex")

    for si, (b, e) in enumerate(shard_ranges):
        S = snames[si]
        sl = subtrees[b:e]
        with open(os.path.join(outdir, f"{S}.lean"), "w") as f:
            f.write(
                f"import {module}.Problem\n\n"
                f"/-! Generated by grid/shard_lean.py: shard {si} covering subtrees [{b}, {e}) of {M} "
                f"(depth {depth}, {sum(s['bits'] for s in sl)} bits). -/\n\n"
            )
            f.write(f"open Interval64 Interval64.KF RealFP.Grid\nset_option maxRecDepth 100000\n\nnamespace {ns}.{S}\n\n")
            for k_local, s in enumerate(sl):
                hvar = f"h{k_local}"
                sub_ref[s["idx"]] = f"{S}.{hvar}"
                h = s["hex"]
                if len(h) <= inline:
                    f.write(f"def {hvar} : String := \"{h}\"\n")
                else:
                    os.makedirs(hex_dir, exist_ok=True)
                    fn = f"{S}_{k_local}.hex"
                    with open(os.path.join(hex_dir, fn), "w") as hf:
                        hf.write(h + "\n")
                    f.write(f"def {hvar} : String := grid_hex% \"hex/{fn}\"\n")
            items = ",\n  ".join(
                f"({kenv(s['env'])}, .job {s['depth']} h{k_local})"
                for k_local, s in enumerate(sl)
            )
            f.write(f"\ndef ls : List (List KI × CLeaf) := [\n  {items}]\n\n")
            f.write(f"theorem ok : ls.all ({leafok}) = true := by\n  native_decide\n\n")
            f.write(f"end {ns}.{S}\n")

    def ptree_term(node):
        if node[0] == "S":
            return f"(.split {node[1]} {node[2]} {ptree_term(node[3])} {ptree_term(node[4])})"
        idx = node[1]
        s = subtrees[idx]
        return f"(.leaf (.job {s['depth']} {sub_ref[idx]}))"

    with open(os.path.join(outdir, "Main.lean"), "w") as f:
        f.write("import RealFPGridXSound.VPure\n" if pure else "import RealFPGrid\n")
        for S in snames:
            f.write(f"import {module}.{S}\n")
        f.write(
            f"\n/-! Generated by grid/shard_lean.py: {M} frontier subtrees at depth {depth} "
            f"in {len(snames)} shards (--check {chk}). -/\n\n"
        )
        f.write(
            f"open Interval64 Interval64.KF RealFP.Grid\n"
            f"set_option maxRecDepth 100000\n"
            f"set_option maxHeartbeats 0\n\n"
            f"namespace {ns}\n\n"
        )
        f.write(f"def topTree : PTree := {ptree_term(top_tree)}\n\n")
        f.write("def passes : List (List PTree) := [[topTree]]\n\n")
        lsx = f"{snames[-1]}.ls"
        for S in reversed(snames[:-1]):
            lsx = f"{S}.ls ++ ({lsx})" if "++" in lsx else f"{S}.ls ++ {lsx}"
        f.write("def ls : List (List KI × CLeaf) :=\n  " + lsx + "\n\n")
        f.write("theorem chain : campaignLeaves passes env0 = some ls := rfl\n\n")
        ok_expr = f"{snames[-1]}.ok"
        for S in reversed(snames[:-1]):
            ok_expr = f"(all_append_of _ _ _ {S}.ok {ok_expr})"
        f.write(f"theorem ok : ls.all ({leafok}) = true :=\n  {ok_expr}\n\n")
        f.write(
            f"/-- The goal on the whole box, from {M} frontier subtrees at depth {depth} "
            f"across {len(snames)} shards. -/\n"
        )
        f.write("theorem holds (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : AnyHolds as xs :=\n")
        f.write(f"  {prove} passes ls (by rw [env0_eq]; exact chain) ok xs hxs\n\n")
        f.write(f"end {ns}\n")

    summary = ", ".join(
        f"[{b},{e}) {sum(s['bits'] for s in subtrees[b:e])}b"
        for b, e in shard_ranges
    )
    print(f"{M} subtrees at depth {depth} -> {len(snames)} shards ({summary}); wrote {outdir}")


if __name__ == "__main__":
    main()
