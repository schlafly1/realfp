# Extended Grid (`xgrid`) extensions: conjunctive atoms, the weighted-combination leaf, explicit cuts, parameters

These extensions were designed together with the N=6 application (spec WEIGHTED_LEAF_SPEC.md,
sha256 dd1de913…aded); they are generic and apply to any `xgrid` problem that uses them. Everything here is **opt-in**.
A problem with none of the new features is checked exactly as the basic `xgrid` checker checks it. The basic
`xgrid` checker (`RealFPGridX/X.lean`, `c/grid_x.c`) is **unchanged**. (Legacy names: the basic form was
"format 5" (X), the extended form "extended format 5" (W); see [CertificateFormats.md §1.0](CertificateFormats.md#10-names-core-grid-grid-and-extended-grid-xgrid).) The extensions live in a separate checker next to it:

| | Lean | C |
|---|---|---|
| problem, tree, decoder, rule (spec) | `RealFPGridX/W.lean`: `WProb`, `WCert`, `decodeW`, `checkW`, `checkGridW` | |
| C checker (trusted under `native_decide`) | `checkGridWT`, `checkGridWT_eq : … = checkGridW … := rfl` | `c/grid_w.c`: `rfg_check_w` (it includes `grid_x.c` with the exported names renamed) |
| soundness | `RealFPGridXSound/W.lean` | |
| tests | `RealFPGridN6Tests/W.lean`, `RealFPGridN6Tests/WSound.lean`, `sphere-packing/n6/realfp/WSpotCheck.lean` | |

`WProb.ofX P` turns a basic `xgrid` problem into an extended one with no new feature. For it:
* `problemTextW (ofX P) = problemTextX P`, so the fnv is the same. This was tested on the basic `xgrid` test problems and on
  the N=6 bulk problem 7f22e4c5bf7fbd96;
* the decoder and every leaf rule are those of the basic `xgrid` form. `checkGridWT`/`checkGridW` give the same verdicts as
  `checkGridX` on all 733 basic `xgrid` test strings. On real N=6 chunks the two C checkers agreed on 395 of 395 job
  leaves (all accepted) and on 395 of 395 one-digit mutations (7 accepted by both);
* `wholds_ofX : WHolds (WProb.ofX P) Ts xs ↔ XHolds P Ts xs`.

## 1. Problem text (`problemTextW`)

```
realfp-grid-problem 5
draft 1
d <d>
split <ds>              only if ds < d (parameters, §4)
auto 1                  optional, as before
wleaf 1                 optional (§3)
xcut 1                  optional (§5)
splitrule …             as before; "weights <ds>" lists ds entries (split variables only)
box … (d lines)
atoms <k>               k plain atoms; a conjunctive atom counts once
  <ordinary block>      "goal le|ge <cb>", "ord", tape, outs, econds, conds (unchanged)
  conj <r>              a conjunctive atom, 2 ≤ r ≤ 16 ...
  <r ordinary blocks>   ... followed by its r component blocks (no nesting)
tables / tabatoms / fams / end   unchanged
```

Validity (`WProb.valid`, checked by `checkGridW`): `0 < ds ≤ d`; every conjunctive atom has 2…16 components; with
`auto 1` every component has ord < 2. A component's tapes are those of an ordinary block over all d variables.

## 2. Conjunctive atoms (`XAtom.conj`)

`XAtom.Holds (.conj cs) x := ∀ c ∈ cs, c.Holds x`. Leaves (`act = none`):

| code | on a conjunctive atom j (`conjOK`) |
|---|---|
| `000 [j]` | every component passes by its natural enclosure (`checkV [c] none (.leaf 0 .nat)`) |
| `001 [j]` | every component passes the centred leaf (`.leaf 0 (cenOf X)`); ord 0 fails |
| `010 [j]` | every component passes the second-order leaf (`.q2 0`); ord < 2 fails. With `auto 1`, `010` is the auto leaf, as in the basic `xgrid` form |
| `0110 [j] …` | **bad** (monotonicity on a conjunctive atom) |
| auto | per plain atom in order: a single atom by its natural leaf, a conjunctive atom when every component passes naturally; then the tab atoms |

There is no new tree code: the decoder looks at atom j. Single atoms decode exactly as before.
`conjOK_sound`: a passing leaf gives `xa.Holds x` for every x in the box.

## 3. The weighted-combination leaf (`wleaf 1`)

### 3.1 Bits

The fam prefix `011110` gets **one more bit, only when `wleaf 1` is set**:

```
011110 0 f r                         fam leaf (f: wOf(#fams) bits, r: wOf(#rows) bits)
011110 1 o M' term_1 … term_M        weighted leaf; o: 1 bit, M' : 5 bits, M = M' + 1 (1 … 32)
  term = j s e m                     j: wOf(k) bits (k = #plain atoms), s: wOf(r_j) bits (0 bits for a single
                                     atom), e: 6 bits, m: 16 bits; weight m · 2^-e
```

A term with `j ≥ k`, `s ≥ r_j` or `m = 0` makes the leaf **bad** (decoding stops there). Inside a monotonicity
subtree the code is bad, as the tab and fam codes are. Without `wleaf 1`, `011110 f r` is the fam leaf as before.
All numbers are MSB first, as everywhere in `xgrid`.

### 3.2 The rule (`wleafOK`, `wCore`)

Term m: plain atom `A = atoms[j_m]`. The slack is component `s_m` of A (or A itself) with expression `e_m`, goal
pattern `cb_m` (the `goal` line's binary64), and signed weight `w_m = +m·2^-e` for `le` and `−m·2^-e` for `ge`.
The guards are A's other components. Let `n = d` (all variables, including parameters), `X` the leaf box,
`p_k = centreBits X_k` (as in `q2F`), `P_k = [p_k, p_k]`, and `δ_k = X_k ⊖ P_k` (`Interval64.sub`).

1. **Guards** (`guardOK`): every guard passes on X by the natural leaf; else by the centred leaf (ord ≥ 1); else by
   the second-order leaf (ord ≥ 2).
2. **Slacks** (`wSlackOK`): ord ≥ 1 (o = 0) or ord ≥ 2 (o = 1); `domConds e_m` hold on X (o = 1: also those of every
   `∂_k e_m`, i.e. all `conds` registers); `cb_m` is finite (not NaN, not ±∞).
3. **Centre**: `cenOKF X (.rat 0) k p_k` for every k (p_k finite and inside X_k).
4. **Registers.** Every `Σ` is `sumQ`: right-nested from the point 0, i.e. `t_0 ⊕ (t_1 ⊕ (… ⊕ (t_{last} ⊕ [0,0])))`.
   Every `[w]` is the point interval of the signed weight (exact in binary64). Every operation is the
   `Interval64` one (`evalFE` = C `iv_add/iv_sub/iv_mul/iv_pown`).
   * `V = Σ_m [w_m] ⊗ (E_m(P) ⊖ [cb_m, cb_m])`, where `E_m(P)` is the value register of e_m on the point box P;
   * `G_k = Σ_m [w_m] ⊗ ∂_k e_m(Y)`, with `Y = X` (o = 0) or `Y = P` (o = 1) (the tape's gradient registers);
   * o = 1: `H_kl = Σ_m [w_m] ⊗ ∂_k∂_l e_m(X)` for **all** k, l < n (row-major n × n, entry
     `hessQ e k l = ∂_{min}∂_{max}`, i.e. the tape's Hessian registers);
   * `lin = Σ_k G_k ⊗ δ_k`;
   * o = 0: `U = V ⊕ lin`;
   * o = 1: `quad = Σ_k Σ_l T_kl` with `T_kk = H_kk ⊗ pown(δ_k, 2)` and `T_kl = (H_kl ⊗ δ_k) ⊗ δ_l` (k ≠ l), and
     `U = (V ⊕ lin) ⊕ ([1/2] ⊗ quad)`.
5. **Pass** iff U has no NaN and `U.hi ≤ 0` (the `gLe` test of an atom with goal `≤ 0`).

The registers are those of the existing per-atom tapes (`tapesV`: value, gradient, Hessian). The weighted leaf
needs no new tape.

**What it proves** (`wleafOK_sound`): for every real x in X some term's plain atom holds. Proof sketch: the
registers enclose `Φ(x) = Σ_m w_m (e_m(x) − r_m)`, where `r_m` is the real value of `cb_m`. This uses the
coordinatewise mean-value expansion `first_expand` (o = 0) or `touch_expand_gen` (o = 1), and linearity. So
`Φ(x) ≤ 0`. If no slack held, every term `w_m (e_m(x) − r_m)` would be > 0: for `le`, `e_m > c_m ≥ r_m`; for `ge`,
`e_m < c_m ≤ r_m` with `w_m < 0`. So some slack holds, and its guards hold by step 1.

## 4. Parameters (`split ds`)

Variables `ds … d−1` are never split. `splitVarX` chooses among `0 … ds−1`. Split, cut and monotonicity variable
fields have `wOf(ds)` bits, and a value `≥ ds` is bad. `splitrule weighted` lists `ds` weights. A `sinmax g`
weight needs `g < ds` for the C path (otherwise the specification runs). Every leaf still uses all d variables:
parameters are ordinary box variables of their whole interval. They are centred in the centred, second-order and
weighted leaves. The theorem (`proveW`) holds at every point of the box, including the exact parameter value.

## 5. Explicit cut points (`xcut 1`)

The cut code `011111 v s` with `s = 11` gets one more bit, only when `xcut 1` is set:
`0 [t i j]` is the table point as before; `1 p` is an explicit cut at the binary64 pattern `p` (64 bits, MSB first).
The rule (`cutChk`: `lo < p < hi`, not NaN) and the decoded node (`split v p`) are unchanged. This also applies
inside monotonicity subtrees.

## 6. Answers to the open questions (spec §10)

1. **Formula**: the plain forms of §3.2 above (not `q2F` on virtual registers), fixed bit-exactly. Two details
   differ from the spec's text. (a) The pass test is `U.hi ≤ 0`, not `< 0`. This is sound because every goal is
   non-strict, and it reuses the `gLe` test. (b) The Hessian sum runs over all ordered pairs (k, l), each
   off-diagonal pair once as `(H_kl⊗δ_k)⊗δ_l`, inside `[1/2]⊗(…)`. It is not `Σ_{k<l}` without the ½. Also, the signed
   weight is one point `[σ·w]`, not `[w]·[σ]`. The constant is the goal pattern `cb` as a point.
2. **Guards**: natural, then centred, then second order (`q2`), as proposed.
3. **Weight word**: 22 bits (6-bit exponent, 16-bit mantissa), as proposed.
4. **Auto on conjunctive atoms**: natural only, as proposed.

## 7. C data (`wData`, `wMeta`)

`rfg_check_w` takes `xData` of the basic `xgrid` view with all d variables and the atom list `cAtoms`: the k slots,
where a conjunctive slot is a placeholder `0 ≤ −1` that never holds, followed by every component in order. It also
takes `wmeta` (u32): `ds, wleaf, xcut, nslots, natoms, zero-goal cb (2)`; then per slot `(kind, first, r)`; then
per C atom `cb` twice (lo32, hi32, lo32, hi32). Limits for the C path: `d ≤ gridMaxD`, at most 1024 C atoms,
`sr ≤ 2`, `l0 < 2^20`. Otherwise `checkGridWT` runs the specification.

## 7a. Deduplicated side conditions (problems with `wleaf 1`)

For a problem with `wleaf 1` the `conds` of every ordinary block (plain atoms and conjunctive components,
in the text and in the C data) list each distinct subexpression's conditions **once**. The rule is a visited set
per expression, by structural equality: `domCondsW e` walks e as `domConds` does (children left to right, then the
node's own conditions) and skips a node already visited in the same walk. f and each ∂_k f get a
fresh visited set, and `econds` is the count for f. This is the order of math's producer (`wexpr.py`,
`domconds(e, out, seen)`). A node `atan2`, `matan` or `ext` gives `never` (once per distinct node); its arguments are not walked.

Lean: `domCondsW`, `tapeTW`, `tapeQW`, `tapeVWRef` (reference), `tapeVW`, `tapesVW`, `atomBlockW` in `RealFPGridX/W.lean`; `problemTextW` and
`wData` use them iff `P.wleaf`. Without `wleaf 1` nothing changes (`tapeVOf`), so `problemTextW (ofX P) =
problemTextX P` still holds byte for byte and every basic `xgrid` text and fnv is unchanged (`X.lean`, `tapeQOf`,
`tapeTOf`, `domConds` are untouched). Fam atoms (ord 0) have no conditions.

**Shared-subexpression tapes.** For `wleaf 1` the tapes are built on a hash-consed DAG
(`RealFPGridX/WTape.lean`, `WD.tapeQD` / `WD.tapeTD`): `ofI` interns the expression (equal ids ⇔ equal trees),
`diffD` / `dsimpD` / `derivD` are `IExpr.diff` / `dsimp` / `deriv` node by node with memos, and `regD` is
`tapeAux ∘ compile` memoized by node with keys made of the operation and the child registers (a register is
emitted once per `tapeAux` key, so the keys correspond and the instruction order, registers and constants are
`tapeAux`'s). The output is the same as the tree-walk reference `tapeVWRef` (`tapeQW` / `tapeTW` with
`domCondsW`); this is tested in `RealFPGridN6Tests/W.lean` (`dag_tapes`: all constructors, repeated subtrees,
nested min-via-abs; `dag_tapes_tests`: the atoms of the basic and extended `xgrid` test problems at ord 0, 1, 2).
On the N=6 local problem (lean-n6 `PL`, 91 plain atoms, 280 blocks) the tree walk took about 240 s per
conjunctive atom for slots with triangle 0 against triangles 1 and 2, and more than 25 min (8.6 GB) for the first slot
with the C2 frame; the DAG builder takes about 37 ms per atom for the former, 7.1 s for the whole
`problemTextW` and 7.3 s for `wData`. Its text is byte-identical to math's `local25w.problem` (17,019,952 bytes,
sha256 847257a4…297e61b5, fnv1a64 46c49fbcddc8891d). The N=6 bulk problem text is unchanged: `problemTextX P` and
`problemTextW (ofX P)` are byte-identical, fnv 7f22e4c5bf7fbd96 (1,476,802 bytes).

Soundness is unaffected: the specification (`checkW`, `wSlackOK`, `checkV`) reads `domConds` and never these lists,
and `checkGridWT_eq` is still `rfl`. The C checker evaluates a sub-list of `domConds e` with the same members, so
the trust in `rfg_check_w` (that it computes `checkGridW`) is the same statement as before.

## 8. Soundness statements (`RealFPGridXSound/W.lean`)

```lean
def XAtom.Holds (xa : XAtom) (xs : List ℝ) : Prop := ∀ a ∈ xa.comps, a.Holds xs
def WHolds (P : WProb) (Ts : List XTab) (xs : List ℝ) : Prop :=
  (∃ xa ∈ P.xas, xa.Holds xs) ∨ (∃ ta ∈ P.tabs, ∃ T, Ts[ta.tab]? = some T ∧ TabAtomHolds ta T xs) ∨
    ∃ F ∈ P.fams, FamHolds F xs

theorem conjOK_sound … (h : conjOK P j k (env.map toIC) = true) : ∃ xa, P.xas[j]? = some xa ∧ xa.Holds xs
theorem wCore_sound … (h : wCore o ws (env.map toIC) = true) :
    ∃ r : GAtom × Rat → ℝ, (∀ p ∈ ws, p.1.P (r p)) ∧ (ws.map fun p => (p.2 : ℝ) * (p.1.e.denote xs - r p)).sum ≤ 0
theorem wleafOK_sound … (h : wleafOK P o ts (env.map toIC) = true) :
    ∃ t ∈ ts, ∃ xa, P.xas[t.j]? = some xa ∧ xa.Holds xs
theorem checkW_sound (P : WProb) (Ts : List XTab) (hT …) (hR …) :
    ∀ c env xs, (∀ X ∈ env, WF X) → Forall₂ (· ∈ toI ·) xs env → checkW P Ts c (env.map toIC) = true → WHolds P Ts xs
theorem proveW (D : WData P Ts) (hT …) (hR …) (bs : List (ℚ × ℚ)) (l0 hex)
    (h : checkGridWT D l0 hex ((boxes bs).map toIC) = true) (xs) (hxs : InBoxes xs bs) : WHolds P Ts xs
theorem wholds_ofX (P : XProb) Ts xs : WHolds (WProb.ofX P) Ts xs ↔ XHolds P Ts xs
```

The only axioms are `propext`, `Classical.choice` and `Quot.sound`; the tests also use `native_decide`
(`RealFPGridN6Audit`).

## 9. For the producer

* Emit the text of §1 and compute the fnv of that text, as before. For a problem without the new lines, nothing
  changes.
* Leaf bits as in §2, §3.1 and §5. The weighted leaf replays §3.2 exactly. Use the existing tapes. Use `cb` from the
  goal line as `C_m`. Accumulate `sumQ` from the last term. Use `U.hi ≤ 0`.
* Term weights are untrusted: any positive `m·2^-e` is sound. The sign comes from the slack's goal direction.
* Parameters: split variables are the first `ds`. Put the never-split variables last.
* Test vectors: `RealFPGridN6Tests/W.lean` (`hw1…hw4` accepted, `hn1…hn6` and `hni` rejected, greedy trees for the
  conjunctive, weighted, explicit-cut and parameter problems).

## 10. CI

No workflow change is needed. The new modules are under the existing `RealFPGridX`, `RealFPGridXSound` and
`RealFPGridN6Tests` globs, and they are audited by `RealFPGridN6Audit`. The new C file is the lakefile target
`grid_w.o` / `extern_lib librealfpgridw`.
