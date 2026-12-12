# N=6 minimal build: producer-facing encodings (DRAFT)

Status: **DRAFT 4, 2026-12-12 (PST), branch wip-n6mvs.** Nothing below is frozen. **[D4] Changes from draft 3 (§11): the auto leaf (an optional problem-text flag line `auto 1`; with it, leaf code `0 1 0` means auto, §3.6), per-root starting depths (root list `draft 2`, §6.2), the collar constant decision (§3.5) and the rows-source sha256 in campaign metadata (§6.4). Without the flag every draft 3 problem text and tree means exactly what it meant; the default N=6 problem text is byte-identical (fnv 7f22e4c5bf7fbd96).** Changes from draft 2 (cut nodes E1/E2 and range minima E5, approved by Roger on Dec 12) are listed in §11 and marked **[D3]** where they occur; changes from draft 1 are marked **[D2]**, and implementation notes for draft 2 are marked **[D2.1]**. **[D3] The format-5 tree grammar and the chunk `top` grammar change (§3.1, §6.3); the problem text, table file, tabjobs and root list do not.** The problem text still carries `draft 1`; a chunk v5 file written with the draft 3 grammar carries `# draft 2` (§6.3). Every new format carries the line `draft 1` and may change before freeze; the tool rejects a draft number it does not know. Formats 1–4, 4c and campaign v4 are unchanged; the new code goes in a sibling checker. Items marked *(planned)* are not implemented yet. Where the implementation turns out different, this file will be updated, and the change logged in §11.

Audience: the producer (the search that writes certificates; "math"). Scope is the approved minimal build:
- the tape fix (prebuilt tapes);
- `sr = 2` weighted split;
- `argMod2`;
- `checkX` with the **tab** leaf (coarse h = 0.1° table only), `checkTabRows` and the per-cell job generator;
- the **fam** leaf;
- the root list.

**[D3]** Also in scope now: cut nodes in trees and in the chunk `top` (E1, E2; the producer's contraction and shave choices are untrusted, a cut is just a split at an explicit point), and range minima for the tab leaf in the C checker (E5). Not in scope: the checker-computed range-minimum cut point (E1(b), deferred), fine table/refinement, re-search. **[D4]** The auto leaf (E1(a)) is now in scope (§3.6).

Conventions as in docs/CertificateFormats.md §2.1:
- "bits" = a binary64 written as 16 lower-case hex digits of its IEEE pattern (big-endian, `struct.pack('>d', x).hex()`);
- RD/RU/RN = binary64 rounding down/up/nearest-even;
- `wOf n` = 0 if n ≤ 1, else ⌈log₂ n⌉;
- tree bit strings are written as hex, MSB of the first digit first, padded with 0 bits.

---

## 1. Overview: the objects and who makes them

| Object | Text form | Who writes it | Who checks it |
|---|---|---|---|
| Problem `XProb` (plain atoms, tab atoms, families, box, split rule) | `realfp-grid-problem 5` (§2) | **Lean** emits it from the Lean `XProb` value (`problemTextX`); producer reads it | the C/Lean checker uses tapes built from the Lean value, never the producer's text |
| Pair table (coarse) | `realfp-grid-table 1` (§4) | producer (L values from `rig_h01.npz`, possibly lowered) | `checkTabRows` with per-cell jobs |
| Witness problem `qs` (15 atoms in a, b, z) | `realfp-grid-problem 4` with `splitrule widest` | Lean (`problemTextV qs env 3 1`), as in the Step 0 pilot | existing format-4 checker |
| Per-cell jobs | `realfp-grid-tabjobs 1` (§5) | `grid/n6/tab.py jobs` **[D2]** or the producer | `checkTabRows` (existing `checkGridV` per cell, sr = 1) |
| Search trees | format 5 bit strings (§3) | **producer** | `checkGridXT` (C `rfg_check_x`, `c/grid_x.c`) = `checkGridX` (Lean spec: `checkX` on `decodeX`) **[D2.1]** |
| Roots and passes | `realfp-grid-roots 1` plus chunk v5 (§6) | producer | Lean chain (`campaignLeavesN`, kernel `rfl`) plus `leafOKX` under `native_decide` |

**Source of truth for problems.** The checker builds every tape from the Lean terms, not from the text. If the producer's problem text differs from the Lean-generated one, the trees it writes decode against the wrong problem and fail. So:
1. Write the problem as a Lean `XProb`, or as Python that emits that Lean source, like `gen_pair_atoms.py` in Step 0.
2. Get `problem.problem` from Lean (`#eval IO.FS.writeFile … (problemTextX P).get!`).
3. Search against that file. Its fnv key (FNV-1a 64 of the bytes, as in format 4) appears in every downstream file.

---

## 2. Problem text, format 5 (draft)

```
realfp-grid-problem 5
draft 1
d <d>                                   1..32 search variables (no parameters: ds = d)
auto 1                                  [D4] optional, right after d: the auto-leaf flag (§3.6); absent = off
splitrule weighted                      optional; absent = cyclic (sr 0); "widest" = sr 1; "weighted" = sr 2
weights <d>                             only with "weighted": d lines, §3.2
  c <bits>                              constant weight
  sinmax <g> <bits>                     weight = bits × m(x_g), §3.2
box <lo bits> <hi bits>                 d lines
atoms <k>                               plain atoms, 0 ≤ k ≤ 256: per atom the version-4 block
                                        (goal, ord, consts, tape, outs, econds, conds), except:
                                        ord 0 ⇒ "outs 1" (f only, no gradient)
tables <T>                              0 ≤ T ≤ 4: per table one line
  table <sha256 of the table file> <n0> <n1> <num> <den> <hlo0> <hhi0> <hlo1> <hhi1> <zlo>
tabatoms <m>                            0 ≤ m ≤ 64: per tab atom
  tab <table index>
  consts / tape                         as in version 4
  outs 7                                registers  w  s0 Y0 X0  s1 Y1 X1
  axes arg arg                          per axis "arg" (u = s − argMod2(Y, X)) or "plain" (u = s; Y, X unused)
fams <F>                                0 ≤ F ≤ 8: per family
  fam <c> <K> <r>                       c row constants (d + c ≤ 32), K rows (1 ≤ K ≤ 65536), r atoms (1 ≤ r ≤ 16)
  r version-4 atom blocks               over d + c variables: x_0..x_{d-1}, then row constants y_0..y_{c-1}; ord must be 0
  K lines of 2c bit patterns            row j: lo_0 hi_0 … lo_{c-1} hi_{c-1}
end
```

Notes:
- **Plain atoms** have `GAtom` semantics (CertificateFormats.md §2.2). In N=6 these are the closest-pair and order atoms: natural leaves, `ord 0`. A strict goal `f < c` is written `f ≤ c − 2^-1100`; Lean builds it from the rational, and the producer writes it the same way in the Lean `XProb`.
- **Tab atom** (§3.4): the expressions `w`, `s0, Y0, X0, s1, Y1, X1` in the d search variables. N=6, pair (i, j):
  - `w = d_ij`;
  - axis 0: `s0 = σ_i`; `Y0 = sin t_j sin Δ` and `X0 = cos t_i sin t_j cos Δ − sin t_i cos t_j`, the arguments of β_ij;
  - axis 1: the same for β_ji with `s1 = σ_j`.
  No side conditions (`conds 0`): `acos` is clamped, and `argMod2` is handled by the leaf itself.
- **Families** (§3.5): row constants are *intervals* (enclosures). For the geocollar, row j = copy j's `(t_k, ψ_k)` for k = 1..5, so c = 10, K = 4320, r = 5.
- Table data is **not** inline. It is passed to the checker separately and identified by its sha256 and header fields. Lean gets it as a module literal (§4.3).
- Limits (draft): d ≤ 32, k ≤ 256, m ≤ 64, T ≤ 4, F ≤ 8, r ≤ 16, K ≤ 65536, tape ≤ 65536 instructions per atom.

**[D2] Syntax confirmations (issue E8).** As math's stand-in `data/problem5.txt` guessed:
- `weights <d>` then d lines `c <bits>` / `sinmax <g> <bits>`, right after `splitrule weighted`, before the box lines;
- `ord 0` atoms have `outs 1` followed by one register line (f only);
- a tab atom is `tab <table index>`, then `consts`, `tape`, `outs 7` (one line of 7 registers: w s0 Y0 X0 s1 Y1 X1), `axes …`;
- family rows: one line per row, 2c hex words separated by single spaces (lo_0 hi_0 … lo_{c−1} hi_{c−1});
- a final `end` line.
Lean's emitter `problemTextX` produces exactly this layout, so the producer can read Lean's file unchanged. **[D2.1] Implemented:** `problemTextX (P : XProb) (Ts : List XTab) (env : List Interval64) : Option String` (`RealFPGridN6/X.lean`); the box is an argument, the `table` lines come from `Ts` (header fields, and the sha256 string stored in `XTab.sha`). Plain `ord 0` atoms and all family atoms are written as `ord 0` blocks: the tape of f only, `outs 1`, then `econds 0` and `conds 0`. Example output: `grid/n6/demo_x.problem`.

### 2.1 Lean shape (for the producer's Lean emitter)

```lean
structure TabAtom where
  tab : Nat                                   -- table index
  w : IExpr                                   -- compared value
  ax : List (IExpr × IExpr × IExpr × Bool)    -- per axis (s, Y, X, isArg); 2 axes
structure FamAtoms where
  c : Nat
  rows : Array (List KI)                      -- [D2.1] K rows of c enclosures, as bit patterns ⟨lo, hi⟩
  as : List GAtom                             -- over d + c variables, ord 0
structure XProb where
  d : Nat
  sr : Nat                                    -- 0 cyclic, 1 widest, 2 weighted
  weights : List SrW                          -- sr = 2 only: .c (w : Float) | .sinmax (g : Nat) (w : Float)
  as : List GAtom                             -- plain atoms
  tabs : List TabAtom
  fams : List FamAtoms
```
Tables are not part of `XProb`. **[D2.1]** The check takes `(P : XProb) (Ts : List XTab)`, with
```lean
structure XTab where
  qs : List GAtom      -- the witness problem the table is certified for (TabCert qs hdr L)
  hdr : TabHdr         -- §4.1, hlo/hhi/zlo as bit patterns
  L : String           -- the L literal: exactly 16·n0·n1 lower-case hex digits (checked: XTab.ok)
  sha : String := ""   -- the table file's sha256, only copied into the problem text
```
The box is passed separately (`env`). Names may still change; the shape is what matters to the producer.

---

## 3. Format 5 certificate tree (draft)

### 3.1 Grammar

```
tree(act) ::= 1 tree(act) tree(act)                split: variable by rule sr, point midF lo hi; children [lo,m] then [m,hi], depth l+1
            | 0 0 0 [j]                           natural leaf, plain atom j
            | 0 0 1 [j]                           centred leaf (needs ord ≥ 1)
            | 0 1 0 [j]                           second-order leaf (needs ord ≥ 2)
            | 0 1 0                               [D4] with the flag `auto 1` and act = none: auto leaf (§3.6), no [j]
            | 0 1 1 0 [j] var inc tree(some j)    monotonicity node (as format 4, with one extra 0 bit)
            | 0 1 1 1 0 t                         tab leaf: t = tab atom index, wOf(m) bits      (act = none only)
            | 0 1 1 1 1 0 f r                     [D3] fam leaf: f = family index, wOf(F) bits;
                                                  r = row index, wOf(K_f) bits                (act = none only)
            | 0 1 1 1 1 1 v s [t i j] tree(act) tree(act)
                                                  [D3] cut: split variable v at the point p (below);
                                                  children [lo,p] then [p,hi], depth l+1   (any act)
[j] = wOf(k) bits when act = none, else absent (j = act);   var = wOf(d) bits;   inc = 1 bit
v = wOf(d) bits;   s = 2 bits;   [t i j] only when s = 11: t = wOf(T) bits (always written, 0 bits when T = 1),
                                 i = wOf(n0_t) bits, j = wOf(n1_t) bits (n0_t, n1_t of table t)
```

**[D3] Cut node (E1, math's prop1 with lean's three amendments).** With X = [lo, hi] the current interval of variable v and m = midF(lo, hi) (= lo·0.5 + hi·0.5, binary64 RN, as for a rule split):

| s | point p |
|---|---|
| 00 | midF(lo, m) |
| 01 | m |
| 10 | midF(m, hi) |
| 11 | L_t[i][j], the table entry exactly as stored (its 64-bit pattern from the L literal; no lifting to zlo) |

- **Bad** (the check fails) if v ≥ d, or (s = 11) t ≥ T, i ≥ n0_t or j ≥ n1_t, or unless **lo < p < hi** (binary64 `<`; so p is not NaN, and a cut on a degenerate interval is bad).
- **Depth:** both children are at depth l + 1, so a cut counts as one level for the rule rotation (l mod d) of sr = 0, 1, 2 (amendment 1).
- **Table index:** for s = 11 the field t is always present, wOf(T) bits (amendment 2).
- **Contexts:** allowed at act = none and inside a monotonicity subtree (act = some j); there its children are again tree(some j) (amendment 3). Inside a monotonicity subtree the fixed variable has lo = hi, so a cut on it is bad. A tab or fam leaf code inside a monotonicity subtree (`0 1 1 1 0`, `0 1 1 1 1 0`) is bad, as before.
- **Lean:** the decoder turns a cut into an ordinary split at the explicit point (`XCert.split v p`, or the format-4 `VCert.split v p` inside a monotonicity subtree; `readCut` in `RealFPGridN6/X.lean`). The checker `checkX` and its soundness proof are unchanged: any non-NaN 64-bit point is a sound split point. C: `read_cut` in `c/grid_x.c`, the same bit-exact computation (two `midF` or one table read).
- **Deferred (E1(b)):** a cut whose point the checker computes (the range-minimum cell). Not part of draft 3.

- Indices are written MSB first. An index out of range, or a tab/fam leaf inside a monotonicity face, decodes to `bad`, which fails. Reading past the end gives 0 bits, as in format 4.
- **N=6 costs** (k = 17 plain atoms, m = 15 tab atoms, F = 1 family with K = 4320):
  - split: 1 bit;
  - plain natural leaf: 3 + 5 = 8 bits;
  - tab leaf: 5 + 4 = 9 bits;
  - fam leaf **[D3]**: 6 + 0 + 13 = 19 bits;
  - **[D3]** cut, s = 00/01/10: 6 + 4 + 2 = 12 bits; s = 11 with the coarse table (T = 1, n0 = n1 = 1200): 12 + 0 + 11 + 11 = 34 bits (plus the two subtrees).
- **[D3]** Cut nodes (E1) and the chunk `top` cut (E2, §6.3) are approved and implemented; draft 2 trees with a fam leaf (`0 1 1 1 1 f r`) are not valid draft 3 trees.
- Writing bits: append bits to a list, pad with 0 to a multiple of 4, emit hex (Step 0's `gen_tree.py` shows the mechanics).

### 3.2 Split rule sr = 2 ("weighted")

Same structure as widest (format 4c), with a weighted score. At depth l, over candidates i = (l mod d + t) mod d for t = 0…d−1 with lo_i < hi_i:
- `width_i = RN(hi_i − lo_i)`;
- `score_i = RN(width_i × weight_i)`;
- pick the candidate with the **largest** score. Ties, and any later score that is not strictly larger (NaN included), go to the earlier candidate in rotation order. With no candidate, take l mod d. Point = midF lo hi.

Weights, evaluated on the current box in binary64 RN:
- `c w`: weight = w.
- `sinmax g w`: weight = `RN(w × m(x_g))`, where `m([lo,hi])` is a cheap upper proxy for max sin on [lo, hi] ⊂ [0, π]:
  - `m = 1` if `hi ≥ 1` and `lo ≤ PI − 1`;
  - otherwise `m = min(max(min(lo, PI − lo), min(hi, PI − hi)), 1)`.
  Here PI = bits `400921fb54442d18`, and every operation is RN.

N=6 suggestion (mirrors rigbnb's width·s):
- `t_k` and `σ_k`: `c 1.0`;
- `ψ_k`: `sinmax <index of t_k> 1.0`.

The rule only affects node counts; soundness never depends on it. But **the producer must implement it bit-exactly**: the tree stores no variables, so a different choice mis-decodes everything below. Reference Python:

```python
import struct
PI = struct.unpack('>d', bytes.fromhex('400921fb54442d18'))[0]
def m_sin(lo, hi):
    if hi >= 1.0 and lo <= PI - 1.0: return 1.0
    return min(max(min(lo, PI - lo), min(hi, PI - hi)), 1.0)
def split_var_w(box, l, weights):        # box: [(lo, hi)]; weights[i] = ('c', w) or ('sinmax', g, w)
    d = len(box); best = None; bs = None
    for t in range(d):
        i = (l % d + t) % d; lo, hi = box[i]
        if not lo < hi: continue
        wt = weights[i][1] if weights[i][0] == 'c' else weights[i][2] * m_sin(*box[weights[i][1]])
        s = (hi - lo) * wt
        if best is None or bs < s: best, bs = i, s      # strictly larger wins; NaN never wins
    return l % d if best is None else best
def midF(lo, hi): return lo * 0.5 + hi * 0.5
```
(CPython floats are binary64 RN. Do not use float32 or fused multiply-add.)

### 3.3 Plain leaves
Plain leaves work exactly as in format 4: the natural enclosure of atom j on the leaf box meets its goal. N=6 suggestions: closest-pair (i, j) ≠ (0, 1) as `d_ij − t_1 ≤ −2^-1100`, using `t_j − t_1` directly for pairs (0, j); order as `t_k − t_{k+1} ≥ 2^-1100`.

### 3.4 Tab leaf (atom t, table T = tabs[t].tab)
On the leaf box, from the tape's natural enclosures:
1. W = enclosure of w; per axis e ∈ {0, 1}: S_e, Y_e, X_e.
2. Per axis, the angle enclosure `A_e = argMod2(Y_e, X_e)` (§3.4.1). If the axis is `plain`, then `U_e = S_e`. If `argMod2` returns "full", the axis is **whole** (all n_e cells). Otherwise `U_e = S_e − A_e` (outward), with the index range from §3.4.2.
3. **[D2]** Pass iff for **every** i in the axis-0 range and every j in the axis-1 range: L[i][j] is not NaN, and **W.hi ≤ zlo, or (zlo < L[i][j] and W.hi ≤ L[i][j])**. Equivalently W.hi ≤ max(L[i][j], zlo). (Draft 1: W.hi ≤ L, with vacuous cells blocking; issue E3.) Cells are certified on the closed interval [zlo, L].

The real statement the leaf proves at x:
`w(x) ≤ zlo  ∨  ∃ a b, a ≡ s0(x) − arg(X0(x) + i·Y0(x)) (mod p) ∧ b ≡ s1(x) − arg(X1(x) + i·Y1(x)) (mod p) ∧ AnyHolds qs [a, b, w(x)]`,
where p = π·num/den and arg = Complex.arg. Any branch works, since 2π is a multiple of p = 2π/3 (the header requires num ∣ 2·den). **[D2]** The caps disjunct is `w ≤ zlo` (non-strict; issue E3). The client's caps lemma covers it, since zlo ≤ RD(2r) < 2r strictly (2r is irrational). Lean: `RealFP.N6.TabHolds`, proved by `tabLeafCore_sound`.

#### 3.4.1 argMod2(Y, X): charts, tried in this order
| Case | Result (interval, outward) | Range |
|---|---|---|
| X.lo > 0 | atan(Y · inv X) | (−π/2, π/2) |
| X.hi < 0 | atan(Y · inv X) + PI | (π/2, 3π/2) |
| Y.lo > 0 (X ∋ 0) | HALFPI − atan(X · inv Y) | (0, π) |
| Y.hi < 0 (X ∋ 0) | (HALFPI − atan(X · inv Y)) − PI | (−π, 0) |
| otherwise (the box meets the origin, including touching it) | **full** | whole axis |
The result encloses a representative of arg(X + iY) mod 2π; a NaN gives "full".

**[D2] Bit-exact operation sequence (issue E4).** All operations are `Interval64`'s, exactly as in a tape (`grid_tape.c`):
- the comparisons are binary64 `<` on the endpoints, in the order of the table;
- the quotient is `Y * inv X` (`iv_inv`, then `iv_mul` by accCorner), the same as a tape's `.div`. Draft 1 wrote Y / X;
- `atan` = [atan_down lo, atan_up hi] (CORE-MATH, `iv64_dir_atan_*`);
- PI = [400921fb54442d18, 400921fb54442d19], HALFPI = [3ff921fb54442d18, 3ff921fb54442d19], added and subtracted with `Interval64.add` / `sub`;
- `U = S − A` is `Interval64.sub`.

Reference: `rfx_argmod2` in `RealFPMathlib/c/rfx_iv.h` (header-only C over realfp's kernels). It is checked equal to Lean's `argMod2` on 3000 boxes (`grid/n6/argmod2_vectors.txt`; Lean test `vectors_eq_lean`, C test `grid/n6/test_argmod2.sh`: 0 mismatches). The producer can drop its 4-ulp widening. **Producer consequence:** a pair whose bearing box (X, Y) touches (0, 0) cannot close by a tab leaf on that axis, except through the whole-axis minimum. Split, or use another atom. This happens when two centres nearly coincide, a case the closest-pair atoms close anyway.

#### 3.4.2 Index range on an axis (n, hlo, hhi)
The real cell k (0 ≤ k < n) is `[k·p/n, (k+1)·p/n]`, and the header guarantees hlo ≤ p/n ≤ hhi (§4.1). For the query `U = [ulo, uhi]` (binary64):
```
qlo = RD(ulo / (ulo >= 0 ? hhi : hlo))
qhi = RU(uhi / (uhi >= 0 ? hlo : hhi))
if any NaN/inf, or |qlo| > 2^50, or |qhi| > 2^50: whole axis
kmin = floor(qlo), kmax = floor(qhi)                 (exact integers)
if kmax − kmin + 1 ≥ n: whole axis, else cells (k mod n) for k = kmin … kmax (mathematical mod, wrapping)
```
Every real u ∈ U lies in a real cell whose index (mod n) is in the range (Lean: `idxRange_sound`, `axis_sound`). **[D2]** The RD/RU divisions are `Interval64` division of point intervals ([div_down, div_up]); `ulo ≥ 0` is tested on the exact value, so −0 counts as ≥ 0. The Lean function `idxRange` matches the Python reference on 360 vectors (`idx_eq_python`).
- **Producer consequence:** σ ranges and bearings need **no** reduction mod 2π or mod p; the checker reduces. Spans of n or more cells use the whole axis.
- **[D3] Range minima (E5).** The pass condition of step 3 is unchanged and stays a scan in the Lean specification (`tabScan`). The C checker answers it from range minima: with K[i][j] = L[i][j] if zlo < L[i][j], else −∞, "every cell of the ranges passes" iff the ranges are empty, or W.hi ≤ zlo, or W.hi ≤ min K over the ranges. That holds because **a table with a NaN entry is invalid** (`XTab.ok` now includes `XTab.noNaN`; every check with that table fails). The C structure is a per-row sparse table over axis 1 plus row minima, built once per process per table: 8·n0·n1·(⌊log₂ n1⌋ + 1) bytes (127 MB for 1200 × 1200), a query costs O(span₀). No file data is needed and nothing changes for the producer, except that wide spans are now cheap. Tested equal to `tabScan` on random ranges (wraps, whole axes, empty ranges, vacuous cells, and a NaN table, where C falls back to the scan).

### 3.5 Fam leaf (family f, row r)
Let `env' = env ++ rows_f[r]`, the d box intervals followed by the c row intervals. The leaf passes iff **every** atom of the family passes its goal by **natural** enclosure on env'.

Real statement: `∃ r < K, ∀ ρ ∈ rowbox_r, ∀ atoms a of f, a.Holds (x ++ ρ)`.

N=6 geocollar, k = 1..5, with row constants y = (tc_1, ψc_1, …, tc_5, ψc_5):
`e_k = cos(t_k − tc_k) − sin t_k · sin tc_k · (1 − cos(ψ_k − ψc_k))`, goal `ge c_W`.
c_W is a **rational ≥ cos(W_eff)**, with W_eff = W − ε_copies (§7).

---

- **[D4] Collar constant (Q1), decided:** keep math's c_W bits `3feffb0278c89d3d`, i.e. W_eff = W − 1e-9 − eps with eps = 1e-9 (an extra 1e-9 margin beyond the copy budget). It is the default `Goals.collar` in `RealFPGridN6/Problem6.lean`; the theorem is about this constant, and the client's assembly uses W_eff ≤ W − eps (the extra margin only helps).

### 3.6 Auto leaf [D4]
- **Flag.** The problem text may have the line `auto 1` right after the `d` line (Lean: `XProb.auto`; `problemTextX` writes the line only when the flag is set). A problem with the flag and any plain atom of `ord ≥ 2` is **invalid**: every check fails (`XProb.autoValid`, part of `checkGridX` and of the C entry `checkGridXTImpl`).
- **Code.** With the flag, at act = none, the code `0 1 0` is the auto leaf: 3 bits, no index. It passes iff some plain atom j passes as a natural leaf (`000 j`), j = 0, 1, …, or else some tab atom t passes as a tab leaf (`01110 t`), t = 0, 1, … (problem order; the first passing atom ends the search). Fam atoms are not tried. Inside a monotonicity subtree (act = some j) `0 1 0` keeps its old meaning (a failing leaf when no atom has ord 2).
- **Without the flag** `0 1 0 [j]` is the second-order leaf, unchanged.
- **Soundness.** A disjunction of the plain natural leaf and the tab leaf; `checkX_sound` has one more case (`autoOK_cases`), no new axiom. `checkGridXT_eq` is still `rfl`.
- **C.** The flag goes into the C data (an eighth header word, internal; no file change); `walkX` tries the same atoms in the same order with the same leaf code. Tests: `RealFPGridN6Tests/XAuto.lean` (C = specification on all one-bit mutations and random strings, with and without the flag; `demoA` end to end; ord-2 atom rejected; the text line).
- **N=6.** `n6Prob g (auto := true)` / `problemText6 g sha (auto := true)` write `grid/n6/n6.auto.problem` (the default text plus the one line; fnv 13793bbb8e0081e6). Math's `out/s200_d3_auto_*.trees` (proposal 010) are accepted by it (§12).

## 4. Table file `realfp-grid-table 1` (draft)

```
realfp-grid-table 1
draft 1
axes 2
period <num> <den>                       p = π·num/den   (N=6: 2 3)
axis <n> <hlo bits> <hhi bits>           2 lines: axis 0, then axis 1
zlo <bits>
qs <fnv of the witness problem, 16 hex>  the version-4 qs problem (variables a, b, z; splitrule widest)
cells <n0·n1>
L <n1 × 16 hex digits>                   n0 lines, each starting "L " [D2]; line i = axis-0 index i; entry j = L[i][j] as bits, no separators
# sha256 <digest of all bytes before this line>
```
- The table's sha256 (in the problem's `table` line) is the trailer digest.
- L values must be finite.
- A cell with `L ≤ zlo` is **vacuous**: it needs no certificate. **[D2]** In a lookup it passes exactly when W.hi ≤ zlo (the caps disjunct), so it no longer blocks closures with W.hi ≤ zlo. A producer may equivalently lift L to max(L, zlo), as math's gen_table.py does (issue E3).
- **[D2]** `qs <fnv>` is informational (the checker does not read it): the FNV-1a 64 of the Lean-emitted qs problem text (`problemTextV qs [0,0]³ 3 1`, every box line `box 0000000000000000 0000000000000000`). `grid/n6/tab.py jobs` checks it against `--qs`.

### 4.1 Header checks done by the checker
- `P = [RD(RD(πlo·num)/den), RU(RU(πhi·num)/den)]`, with πlo = `400921fb54442d18` and πhi = `400921fb54442d19`.
- Require `RU(hlo·n) ≤ P.lo` and `RD(hhi·n) ≥ P.hi`. Together these give hlo ≤ p/n ≤ hhi.
- **[D2]** Also: 0 < hlo; hlo, hhi and zlo finite; num > 0, den > 0 and num ∣ 2·den (so 2π is a multiple of p). Lean: `TabHdr.ok`, `hdr_bounds`.
- **Canonical values for N=6** (n = 1200, p = 2π/3): `hlo = 3f5c987103b761f4`, `hhi = 3f5c987103b761f6`. These are the tightest values that pass, 1 ulp either side of radians(0.1) = `3f5c987103b761f5`.
- **zlo:** the producer guarantees zlo ≤ the true 2r(θ_t), rounded down. The client's caps lemma covers d < zlo.

### 4.2 Cell boxes (what each per-cell job proves)
Cell (i, j) has the three-variable box
`[RD(i·hlo0), RU((i+1)·hhi0)] × [RD(j·hlo1), RU((j+1)·hhi1)] × [zlo, L[i][j]]`.
Each product is rounded once, and RD(0·h) = 0. This box encloses the real cell × [zlo, L] (Lean: `cellI`, the kernel product `KI.mul` of point intervals, which is exactly RD/RU; `mem_cellI`). **[D2]** Confirmed bit-equal to the Python reference on 68 cells (`boxes_eq_python`), and by math on all 1201 edges per axis. The job is a **format-4c** tree (sr = 1, act = none, l0 = 0) for qs on that box: `checkGridV qs 3 0 hex none box 1`.

Reference Python (exact directed products):
```python
import math
from fractions import Fraction as F
def rd(q):                       # largest binary64 <= q
    x = float(q)
    while F(x) > q: x = math.nextafter(x, -math.inf)
    while F(math.nextafter(x, math.inf)) <= q: x = math.nextafter(x, math.inf)
    return x
def ru(q): return -rd(-q)
def cell_box(i, j, hlo0, hhi0, hlo1, hhi1, zlo, L):
    return [(rd(F(i) * F(hlo0)), ru(F(i + 1) * F(hhi0))),
            (rd(F(j) * F(hlo1)), ru(F(j + 1) * F(hhi1))), (zlo, L)]
```
Step 0 used ptrig's boxes (i·h ± 1e-9), which contain these, so its L values should re-certify. But the jobs must be **re-run on these exact boxes**, because the box bits are part of what a job proves. A cell that fails at the numpy L: lower L (always sound) and retry; at or below zlo the cell is vacuous.

### 4.3 In Lean
- The table is a module `TabCoarse.lean`: `def tabL : String := "…"`, the 1200 rows concatenated (23,040,000 hex characters; Step 0: about 2.5 s to build, < 1 GB, about 1 s to load).
- The header is a Lean structure.
- The C checker decodes the literal once per process. The Lean spec reads entry k as hex digits [16k, 16k+16).

---

## 5. Per-cell jobs `realfp-grid-tabjobs 1` (draft)

```
realfp-grid-tabjobs 1
draft 1
table <sha256>
qs <fnv>
sr 1
rows <i0> <i1>                         rows i0 ≤ i < i1 of axis 0
r <i> <job_0> <job_1> … <job_{n1−1}>   one line per row; job_j = format-4c hex for cell (i, j), or "-" if L[i][j] ≤ zlo
# sha256 <digest>
```
- Step 0 measured about 10.6 hex digits per coarse cell, i.e. about 16 MB for the whole table, and about 2 core-hours of search.
- Lean: `checkTabRows Th tabL qs sr i0 i1 jobs = true` by `native_decide`, one module per few rows. Assembly: `TabCert T qs` (every non-vacuous cell's box satisfies `AnyHolds qs`) from row ranges covering 0..n0.
- **[D2] Commands (implemented, Python over the existing tool):**
  - `grid/n6/tab.py jobs TABLE --qs QS.problem --rows I0:I1 [--threads N] --bin realfp-grid -o JOBS` runs `realfp-grid batch` per cell on the §4.2 boxes (sr = 1), writing and deleting the per-cell problem files in chunks. Measured: 3,600 coarse cells in 5.6 s on 8 threads, 10.7 hex digits per job; the whole table is about 37 min on 8 threads.
  - `grid/n6/tab.py lean TABLE JOBS... --module-prefix P --qs-module M --qs-def T -o DIR [--rows-per-module R]` writes `P/Data.lean` (header and L literal) and `P/Rows<i0>.lean` (`checkTabRows … = true := by native_decide`).
  - `grid/n6/tab.py check TABLE` (header check and sha256), `tab.py header N` (tightest hlo, hhi), `tab.py make-table` (test tables from an npz).
  - Verification is the Lean check itself: 3,600 cells (three rows of the full 1200 × 1200 table) take 2.8 s of module build, including loading the 23 MB literal.
- **[D2]** The producer may write JOBS itself, if it uses the same boxes (§4.2) and sr = 1. The `r <i> …` lines must have exactly n1 entries, and `-` exactly where L ≤ zlo.
- Lean assembly: `rowsOK_of_check` (per module), `rowsOK_trans`, `TabCert = RowsOK 0 n0`.

---

## 6. Roots and passes (draft)

### 6.1 Lean
- `campaignLeavesN (passes : List (List PTree)) (roots : List (List KI))` = `chainLeaves … passes roots`. Pass 0 has one tree per root, in order; pass p+1 has one tree per open leaf of pass p, in preorder.
- Leaves: `CLeaf.job l0 hex`, now checked by `leafOKX D` (`D : XData P Ts`, the prebuilt C data; `checkGridXT`, format 5, on the leaf's box); and `CLeaf.opn`. **[D2.1] Implemented** in `RealFPGridN6/Roots.lean`: `campaignLeavesN passes roots` (mode B), `campaignLeaves passes box0 = campaignLeavesN passes [box0]` (mode A, `rfl`), `openRoots t box0` (the open leaves of the above tree, in preorder: the mode-A cross-check against a root list), `rootsText` / `parseRoots` (§6.2). **[D4]** Per-root depths: `leavesD t l0 box` / `openRootsD t l0 box` (open leaves with their depths; `openRootsD_boxes`: its boxes are `openRoots`), `campaignLeavesD passes roots` over `(depth, box)` roots with `campaign_soundXD`, and the `draft 2` root list (`rootsTextD` / `parseRootsD`). The chain itself needs no depth (every `job` record carries its own); the depth of a root is the `l0` for decoding a pass-0 chunk on it (`topTreeX … l0 box`), and a cross-check. Soundness: `campaign_soundX` (every root), `proveCampaignX` (rational box0).
- PTree splits are explicit (variable, point). Any non-NaN point is sound.
- **Root coverage, recommended mode A:** the 143,916 roots are not trusted. They are the open leaves of an "above" tree over box0 (the 381,327 nodes down to level 20), given as pass 0 of `campaignLeavesN passes [box0]`. The chain check proves, bit for bit, that the roots are exactly those leaves, and the final theorem covers box0. In mode B (trusted root list), the theorem covers only the union of the roots, and the client proves coverage.
- **[D2] (issue E7)** Agreed: roots20.npz (contracted, shaved and shuffled) cannot be the open leaves of a checked tree, so mode A needs roots regenerated by the producer's own above tree. realfp needs nothing more for that than pass 0 = that tree (a chunk with `top`/`open` records). The roots file stays a cross-check, and the near/bulk split is the producer's choice: any partition of the open leaves into passes works, as long as the order rule of §6.3 holds.

### 6.2 Root list file (cross-check and chunk naming)
```
realfp-grid-roots 1
draft 1
problem fnv <16 hex>
d <d>
roots <N>
<lo_0 hi_0 lo_1 hi_1 … lo_{d−1} hi_{d−1}>     N lines, bits (same order as a chunk's "box" line)
# sha256 <digest>
```
**[D4] Draft 2 (per-root depth).** Same layout with `draft 2` in line 2, and each root line starts with the root's starting depth (decimal): `<depth> <lo_0 hi_0 … lo_{d−1} hi_{d−1}>`. The open leaves of math's cuts top have depths 23–86. `draft 1` files are still read by `parseRoots` (unchanged); each parser rejects the other draft. Lines starting with `#` are comments (not checked).

### 6.3 Chunk file v5 (what the producer writes per shard)
```
# realfp-grid chunk v5
# draft 2                   [D3] (draft 1 = the 1/0 top of DRAFT 2)
# problem fnv <16 hex>
# campaign pass <p> index <k>
root <ref>                  informational: "-" (box0), "#<k>" (root k), or "@<p'>:<k'>/<q>" (open leaf q of chunk k' of pass p')
box <2d bits>               this chunk's root box; must equal the chain's box bit for bit
top <hex>                   [D3] per node: 1 = rule split (variable by sr, point midF); 01 v s [t i j] = cut (§3.1); 00 = a record
job <depth> <hex>           a closed subtree: a format-5 tree (§3), act = none, rooted at that depth
open <depth>                an unclosed leaf; the next pass has one chunk for it
end <jobs> <opens>
# sha256 <digest>
```
- Records match the `00` nodes of `top` in preorder.
- **[D3] (E2)** `top` grammar: `1` = rule split, as before; `01 v s [t i j]` = cut with exactly the fields, points, bad rules and depth rule of a tree cut (§3.1), children in preorder; `00` = the next record (`job` or `open`). The `top` tree is not trusted: Lean turns it into a `PTree` with explicit (variable, point) splits (`topTreeX P Ts top records l0 box` in `RealFPGridN6/Roots.lean`; `none` on a bad cut or a record count mismatch), and the chain check accepts any non-NaN point.
- Depth matters only to the cyclic and widest rules (l mod d), but always write the true depth from box0.
- `grid/campaign_lean.py --format 5` *(planned)* turns chunks into PTrees with explicit points.
- Ordering, N=6:
  - pass 0 = one chunk, the above tree over box0; its `open` records in preorder are the roots;
  - pass 1 = one chunk per root, in root order (a bulk shard is a run of consecutive chunks);
  - pass 2 = the near roots' subroot chunks, in preorder of pass 1's open leaves.
- Commands *(planned)*:
  - `realfp-grid campaign init DIR --problem P5 --roots ROOTS [--above ABOVE.chunk]`;
  - `realfp-grid campaign check DIR` (C checker over every job, plus the chain check);
  - `realfp-grid verify CERT --problem P5 --tables T...` for a single format-5 certificate.

---

### 6.4 Campaign metadata [D4]
- **Rows source (Q3).** The family rows are binary64 values computed from `/workspace/n6proto/strong/global/rig/n6_best.json`, sha256 `226e6edd9d72aba2e5f2dd0f7cee6180c4c38bd7446bb6ecd687f20398c076a0`. The problem text has no comment lines, so this goes into the campaign metadata: the root list and every chunk carry the comment line `# rows n6_best.json sha256 <hex>` (ignored by the parsers; for the record), the campaign summary JSON records the same, and `RealFPGridN6/Problem6.lean` has it as `rowsSource`. The rows themselves are checked by value (`Problem6Rows.lean` = rows of `problem5.txt`); a different JSON means regenerated rows, a new problem fnv and a re-review.

## 7. What the producer must guarantee

1. **Problem identity.** Search against the Lean-emitted `problem.problem` (§1); never hand-edit it.
2. **Outward boxes.** box0 endpoints enclose the real box, lo rounded down and hi rounded up (e.g. `t_1 ∈ [RD(2r), RU(π/2)]`, `ψ_k ∈ [0, RU(2π)]`, `σ ∈ [0, RU(2π/3)]`). Every other box comes from midF splits and is automatically fine.
3. **Constants as enclosures.**
   - Prefer exact IExpr constant subexpressions: `.pi`, `.sqrt`, `.acos`, `.tan` of rationals. For example, R(θ_t) = acos(1/(tan(π/3)·tan(θ_t/2))), with θ_t the exact rational value of its binary64. The checker encloses these outward at every leaf, so no margin argument is needed.
   - Rationals are exact.
   - If you use rational *approximations* of irrational constants (as Step 0 did), you owe the margin argument (review §3, obligation A).
   - Family row constants are intervals and must contain the intended values.
4. **Margins and strictness.**
   - Tab test **[D2]**: `W.hi ≤ zlo`, or `zlo < L` and `W.hi ≤ L`.
   - Plain and family goals are rationals; write a strict `<` with `2^-1100`. **[D2]** Confirmed (issue E6): Lean rounds the goal bound outward, so `f ≤ 0 − 2^-1100` gets bits `8000000000000001` (−2^-1074) and `f ≥ 0 + 2^-1100` gets `0000000000000001` (test `strict_bits`). Both are strict, and both are what math's text has.
   - Collar: `c_W ≥ cos(W − ε)`, where ε bounds each binary64 copy centre's distance from the exact q*(6) copy (C6).
   - Table zlo ≤ 2r, rounded down.
5. **Period handling.** Write raw angles; the checker takes axis values mod p = π·num/den using p/n ∈ [hlo, hhi]. Do not pre-reduce with float arithmetic: any representative is fine, but a reduction that changes the real value is not. Bearings enter only through `argMod2` (§3.4.1). realfp's `atan2` op is still available, but it gives the whole range across its branch cut.
6. **Bit-exact split rule** (§3.2) and preorder (§3.1).
   - The checker recomputes every leaf test with realfp's directed-rounding kernels. A leaf that passes in numpy but fails in realfp makes the whole job fail, so test leaves with realfp arithmetic.
   - Planned: a C library entry `rfg_x_leaf(P, Ts, box, leafcode) → bool` with a Python ctypes wrapper, which gives exactly the checker's answer.
   - Until then, run `realfp-grid verify` per shard and re-split the failures.
7. **Tables.** The L values must re-certify on the §4.2 boxes; lower any that fail. The table file and its literal must be byte-identical to what the jobs were made against (sha256).
8. **Ordering.** Chunk, pass and root order as in §6.3. Each chunk's box must equal the chain's box bit for bit.
9. **Limits** as in §2. N=6 needs d = 15, k = 17, m = 15, T = 1, F = 1 (c = 10, K = 4320, r = 5).

---

## 8. Soundness summary (what realfp will prove, for the client's assembly)
- `checkX_sound`: if `checkX P Ts tree box = true` and `TabCert` holds for each table, then ∀ x ∈ box: (some plain atom holds) ∨ (some tab atom holds, §3.4 statement) ∨ (some family holds, §3.5 statement). The proof uses `argMod2_mem`, the index lemmas (monotone floor, wrap, whole axis), `GAtom.g_sound` on extended boxes, and `checkV_sound` (for the `TabCert` jobs).
- **[D2.1]** `checkGridXT_eq`: the C-backed `checkGridXT D` equals the specification `checkGridX P Ts` by definition (`rfl`); `checkGridX` = table checks (`XTab.ok`), `env.length = d`, and `checkX` on `decodeX`. `proveX` / `proveXSpec`: an accepted check on a rational box plus `TabCert` for each table gives `XHolds P Ts` at every point. `checkGridVT_eq`: the prebuilt-tapes variant equals `checkGridV` (§9).
- `campaign_soundX` **[D2.1]** (was `campaign_soundN`): chain plus `leafOKX` on every closed leaf ⇒ `XHolds` on every root; `proveCampaignX`: on box0 in mode A.
- **[D3]** Cuts need no new theorem and no new axiom: they decode to explicit splits, which `checkX_sound` and the chain soundness already cover. `proveX`, `proveCampaignX` apply unchanged to trees and `top` trees with cuts (tests `demoCut`, `demoTop`). Range minima are inside the C implementation of `checkGridXT` (same `implemented_by` trust as before; `checkGridXT_eq` unchanged).
- **[D4]** Auto leaf: one more case of `checkX_sound` (`autoOK_cases`: a passing auto leaf is a passing natural leaf of some plain atom or a passing tab leaf of some tab atom); `proveX` applies unchanged (test `demoA`). Per-root depths: `campaign_soundXD` (from `campaign_soundX`), `openRootsD_boxes`.
- Trust: standard axioms plus one `native_decide` axiom per check, the same as format 4. **[D2]** The new modules are covered by a separate audit, `lake build RealFPGridN6Audit` (standard axioms only; `native_decide` only in RealFPGridN6Tests); they stay outside the default umbrella.

## 9. Tape fix (no format change)
`checkGridVImpl` rebuilds the tapes from the IExpr on every call (Disj.lean:227); that took 0.41 s for the 15 pair atoms in Step 0. New: `TapesV` is built once (`tapesV as d`, a closed term per module), and `checkGridVT tp as d l0 hex act env sr` is proved equal to `checkGridV` when `tp = tapesV as d`. `leafOKRT`, `checkTabRows` and `checkX` take prebuilt tapes the same way. Step 0 measured 168 µs per cell with the tapes hoisted.

## 10. Open points the producer can influence
- Whether 2 axes with `arg`/`plain` cover all uses (the fine table will later add a refinement block to §4).
- Family limits (K ≤ 65536, r ≤ 16), and whether rows should be degenerate binary64 points (then ε = C6) or intervals.
- Whether the mono code's extra bit matters (N=6 uses no mono nodes).
- **[D4]** Auto leaf: done (§3.6), with math's proposal 010 under the flag `auto 1`. *(Draft 3 text:)* **[D3]** Auto leaf (E1(a), plain and tab atoms only, first passing atom in problem order): acceptable, but it needs a bit code. Math's prototype reuses `0 0 1` (the centred-leaf code, unused when every plain atom has ord 0); that would change the meaning of an existing code, so it is not in draft 3. Proposal welcome.
- **[D3]** The computed range-minimum cut point (E1(b)) is deferred.

## 11. Change log
- Draft 1 (2026-12-12): first version.
- **Draft 2 (2026-12-12, after math's ISSUES_FOR_LEAN.md):**
  - E3: the caps disjunct is `w ≤ zlo`; the tab cell test is W.hi ≤ zlo or (zlo < L and W.hi ≤ L); vacuous cells close with W.hi ≤ zlo.
  - E4: argMod2's quotient is `Y * inv X` (was Y / X); the operation sequence is fixed; C reference `rfx_iv.h` plus vectors.
  - E6: tiny strict constants confirmed (bits 8000000000000001 / 0000000000000001).
  - E7: mode A with regenerated roots confirmed; nothing extra is needed from realfp.
  - E8: v5 syntax confirmed (§2); `problemTextX` planned as the first checkX step.
  - E9: §4.2 boxes confirmed; the fam leaf cost changes only if prop1 is adopted; a second collar width can be a second family (F ≤ 8).
  - Table file: `L ` line prefix, `qs` defined, extra header checks (0 < hlo, finite values, num ∣ 2·den).
  - §5 commands are `grid/n6/tab.py`; the producer may write tabjobs itself.
  - E1/E2 (cut nodes) and E5 (range minima in the C checker) are pending approval; see the realfp notes e1-e5-assessment.md.
- **Draft 2, implementation notes [D2.1] (2026-12-12, no bit-grammar or text-layout change):**
  - `problemTextX P Ts env` implemented (E8); `XTab` (qs, hdr, L, sha) replaces the sketched `Tab`; `FamAtoms.rows` are bit patterns (`List KI`).
  - `checkX` / `decodeX` / `checkGridX` (spec) and `checkGridXT` (C `rfg_check_x` in `c/grid_x.c`) implemented. A plain leaf, second-order leaf or monotonicity node is checked by the format-4 `checkV` (a monotonicity subtree decodes to a format-4 tree), so plain `ord 0` atoms may still use centred leaves and monotonicity nodes, even though their text block has `outs 1` (the C checker uses the full format-4 tape internally; the f register computes the same value).
  - The C checker includes `grid_tape.c` verbatim (entry points renamed), so the format-4 leaf code is literally the existing checker's. It is serial for now (no threads).
  - A table must pass `XTab.ok` (header §4.1, and an L literal of exactly 16·n0·n1 lower-case hex digits), else the whole check fails.
  - Campaign side: `leafOKX D`, `campaignLeavesN`, `openRoots`, root list text (§6.2) implemented.
- **Draft 3 (2026-12-12, approved by Roger: "cut nodes and table range minima ... with lean's amendments"):**
  - **Grammar change (§3.1):** fam leaf is now `0 1 1 1 1 0 f r` (19 bits in N=6); new cut node `0 1 1 1 1 1 v s [t i j] tree tree` (s = 00/01/10: quarter/half/three-quarter midF points, 11: table entry L_t[i][j]); bad unless lo < p < hi; depth l+1; t always written; allowed inside monotonicity subtrees.
  - **Chunk `top` change (§6.3):** `1` rule split, `01 v s [t i j]` cut, `00` record (was `1` / `0`); chunk header `# draft 2`.
  - **Table validity (§3.4):** a table with a NaN entry is invalid (`XTab.noNaN` in `XTab.ok`). The tab leaf's pass condition is unchanged.
  - C checker: cut nodes, range minima (per-row sparse table), same results as the Lean specification (differential tests).
  - Lean API: `decodeX P Ts l0 hex env` (now takes the tables, for s = 11), `readCut`, `topTreeX`, `XTab.noNaN`; test hook `tabQueryC` (C range query).
  - Deferred: computed range-minimum cut (E1(b)). Not encoded: auto leaf (E1(a)), §10.
- **Draft 4 (2026-12-12):**
  - **Auto leaf (§3.6):** optional problem-text line `auto 1` after `d`; with it, `0 1 0` at act = none is the auto leaf (plain atoms as natural leaves, then tab atoms, problem order, first pass); a flagged problem with an `ord ≥ 2` atom is invalid. Without the flag nothing changes. Lean spec, C, soundness (`autoOK_cases`), tests (`XAuto.lean`). C data header: 8 words (internal).
  - **Root list draft 2 (§6.2):** a starting depth per root; `openRootsD`, `campaignLeavesD`, `campaign_soundXD`; round-trip test.
  - **Q1 (§3.5):** keep c_W = `3feffb0278c89d3d` (W − 1e-9 − eps).
  - **Q3 (§6.4):** n6_best.json sha256 in campaign metadata (comment line in roots/chunks, summary JSON, `rowsSource`).
  - **Real path (§12):** the Lean-backed checker on samples of math's files.

## 12. Real-path check [D4]
`RealFPGridN6/RealPath.lean`, run by `lake lean ../grid/n6/RealPath.lean` (from RealFPMathlib/; reads math's files, read-only). The real `checkGridXT` (C walker, Lean sin/cos/acos closures) on `n6Prob` with math's `tab_d2.table` (sha 9c8719bd…, header checked against `hdr6`, L = the `L ` lines):
- load: table text 0.37 s; `XData.build` (tapes, `XTab.ok` incl. no-NaN over 1.44M entries) 0.5 s; first tab query (C range-minimum cache) 0.1 s.
- `s200_d3_cuts_*` (first 25 trees per file, roots from `data/sample200.f64`): 100/100 accepted, 104,816 nodes, 0.29 s = 2.8 µs/node; specification `checkGridX` agrees on 10/10 sampled trees; 9/9 one-digit flips rejected.
- `s200_d3_auto_*` with `auto 1`: 100/100 accepted, 3.0 s = 28 µs/node (failed plain-atom tries before the passing atom); specification agrees on 10/10; 9/9 flips rejected.
- `out/top/cuts.chunk`: parsed (1,207,967 records) 0.76 s; `topTreeX` 0.72 s; `openRootsD` gives 46,572 open roots, depths 23–86, **bit for bit equal to cuts.open.f64 / cuts.open.depth**; every one of the 1,161,395 job records' depth equals the decoded depth; 400 job records (every 2903rd) accepted, 38 µs/record.

