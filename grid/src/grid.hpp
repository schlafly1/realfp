/* realfp-grid: problem format, certificate output, engine interface. */
#pragma once
#include <stdint.h>
#include <string>
#include <vector>

/* variables of a problem; must not exceed the C checker's RFG_MAXD (c/grid_tape.c, = RealFP.Grid.gridMaxD) */
#ifndef RFG_MAXD
#define RFG_MAXD 32
#endif
/* the static GPU engine of formats 1-3 (gpu.cu, eval_box) keeps its old array size; make_gpu
   returns nullptr (CPU engine) above it. The JIT kernels size their arrays by the problem's d. */
#define RFG_GPU_MAXD_STATIC 16
/* atoms of a format-4 problem (= RFG_MAXATOMS of the C checker, RealFP.Grid.gridMaxAtoms) */
#define RFG_MAXATOMS 256
#define RFG_MAXT 65536  /* tape instructions (= RealFP.Grid.maxTapeLen and RFG_MAXREG of the C checker) */

struct Problem {
  uint32_t d = 0;
  double lo[RFG_MAXD], hi[RFG_MAXD];   /* the box (binary64, as in Lean's (boxes bs).map toIC) */
  bool upper = true;                   /* f <= c (le) or c <= f (ge) */
  double c = 0;                        /* the bound (binary64 of KI.ofRat c: .lo for le, .hi for ge) */
  std::vector<double> k;               /* constants: lo, hi pairs */
  std::vector<uint32_t> code;          /* tape: op, a, b */
  uint64_t fnv = 0;                    /* FNV-1a 64 of the problem text */
  /* format 2 (`interval_grid (taylor := true)`): centred-form leaves. outs = registers of f and of
     its d partial derivatives (format 1: outs = {n - 1}); conds = (kind, register) pairs of the
     side conditions (kind 0: enclosure > 0, 1: enclosure excludes 0, 2: never) */
  bool fmt2 = false;
  std::vector<uint32_t> outs;
  std::vector<uint32_t> conds;
  /* format 3 (`interval_grid (taylor := 2)`, implies fmt2): second-order leaves. outs also lists
     the d*d Hessian registers (row-major); conds lists the side conditions of f (`necond` of
     them, used by the centred form) and then those of every d/dx_j f. */
  bool fmt3 = false;
  uint32_t necond = 0;
  uint32_t n() const { return (uint32_t)(code.size() / 3); }
  uint32_t nf() const { return outs[0] + 1; }          /* registers needed for f */
  uint32_t ncond() const { return fmt3 ? necond : (uint32_t)(conds.size() / 2); }   /* of f */
  uint32_t ncondAll() const { return (uint32_t)(conds.size() / 2); }
};

bool read_problem(const char *path, Problem &P, std::string &err);

struct Opts {
  int maxDepth = 0;          /* levels below the root (0: 30 per variable, at most 1000) */
  uint64_t maxBoxes = 0;     /* evaluations (0: unlimited) */
  uint64_t cap = 0;          /* boxes per level per run (0: from memory budget) */
  int threads = 0;           /* CPU threads (0: all) */
  bool verbose = false;
};

struct Stats { uint64_t boxes = 0, leaves = 0, cen = 0, q2 = 0; int maxLevel = 0; };

/* One breadth-first run from a forest of R root boxes (AoS: root r, variable j at roots[2d r + 2j],
   [.. + 1]) at depth l0. flags[j] (j = level - l0) holds one byte per node of that level in BFS
   order: 0 leaf (goal proved on the box), 1 split, 3 centred-form leaf (format 2), 4
   second-order leaf (format 3). RUN_OVERFLOW: the next level would exceed
   `cap` boxes; flags are complete down to the last level evaluated, and `holes` gets the boxes
   (AoS, BFS order) of that level's split nodes, to be continued by the caller. */
enum RunStatus { RUN_OK = 0, RUN_OVERFLOW = 1, RUN_FAIL = 2 };
struct FailInfo { int level; double box[2 * RFG_MAXD]; double flo, fhi; };

struct Engine {
  virtual ~Engine() {}
  virtual const char *name() const = 0;
  virtual RunStatus run(const double *roots, uint64_t R, int l0, int maxLevel, uint64_t cap,
                        std::vector<std::vector<uint8_t>> &flags, std::vector<double> &holes,
                        Stats &st, FailInfo &fi) = 0;
  virtual uint64_t default_cap() = 0;
  /* Min/max exploration: evaluate n boxes (SoA, stride n: box[(2j)*n+i] = lo of var j) -> the
     enclosure of f on each box and of f at its midpoint. */
  virtual void eval_mm(const double *box, uint64_t n, double *flo, double *fhi, double *plo,
                       double *phi) = 0;
  /* Format 4 (one atom): the first leaf test that holds on each of n boxes (SoA as eval_mm):
     code 0 none, 1 natural, 2 centred (fmt2), 3 second order (fmt3). false: not implemented. */
  virtual bool leaf_batch(const double *box, uint64_t n, uint8_t *code) { (void)box; (void)n; (void)code; return false; }
};

Engine *make_cpu(const Problem &P, const Opts &o);
Engine *make_gpu(const Problem &P, const Opts &o, bool fp32);   /* nullptr if no GPU */
bool gpu_available(std::string &desc);
/* the first CUDA error of the format-4 leaf batches (gpu.cu), "" if none */
std::string gpu_leaf_error();

/* ---- format 4 (disjunctions, monotonicity nodes; docs/GPU.md) ----
   One Problem per atom (disjunct), fmt2 always set (fmt3 when its ord >= 2), sharing d and the
   box. AtomEval runs the checker's leaf tests and the monotonicity test on one box given as
   interleaved lo, hi pairs (box[2j], box[2j + 1]). */
struct Problem4 {
  uint32_t d = 0;
  /* split variables: only x_0 .. x_{ds-1} are split (splitVar ds); x_ds .. x_{d-1} are parameters
     whose interval is never split (`split ds` in the problem file; interval_grid (param := x)) */
  uint32_t ds = 0;
  /* split rule (`splitrule widest` in the problem file; interval_grid (split := widest)):
     0 splitVar (format 4), 1 splitVarW (format 4c) */
  uint32_t sr = 0;
  double lo[RFG_MAXD], hi[RFG_MAXD];
  std::vector<Problem> atoms;
  std::vector<uint32_t> ord;
  uint64_t fnv = 0;
};
bool read_problem4(const char *path, Problem4 &P, std::string &err);
/* The checker's split variable at depth l (env: interleaved lo, hi; ds split variables):
   sr = 0 `splitVar` (first lo < hi in the cyclic order from l % ds, else l % ds); sr = 1
   `splitVarW` (format 4c: the largest binary64 width hi - lo among lo < hi, ties and NaN widths to
   the first in that order). Mirrors RealFPGridNative/Disj.lean and split_var in c/grid_tape.c. */
static inline uint32_t rfg_split_var(uint32_t sr, uint32_t ds, uint32_t l, const double *env) {
  uint32_t i0 = l % ds;
  if (sr == 1) {
    int have = 0; uint32_t best = i0; double bw = 0;
    for (uint32_t t = 0; t < ds; t++) {
      uint32_t i = (i0 + t) % ds;
      if (env[2 * i] < env[2 * i + 1]) {
        double w = env[2 * i + 1] - env[2 * i];
        if (!have) { have = 1; best = i; bw = w; }
        else if (bw < w) { best = i; bw = w; }
      }
    }
    return best;
  }
  for (uint32_t t = 0; t < ds; t++) { uint32_t i = (i0 + t) % ds; if (env[2 * i] < env[2 * i + 1]) return i; }
  return i0;
}
bool is_problem4(const char *path);

struct AtomEval {
  virtual ~AtomEval() {}
  virtual uint32_t nregs() const = 0;
  virtual bool nat(const double *box, void *R) const = 0;      /* natural enclosure proves the goal */
  virtual bool cen(const double *box, void *R) const = 0;      /* centred form */
  virtual bool q2(const double *box, void *R) const = 0;       /* second order (ord >= 2 only) */
  /* monoOK sign: +1 (d/dx_i >= 0), -1 (<= 0), 0 (no sign, or a side condition of f fails) */
  virtual int mono_sign(const double *box, uint32_t i, void *R) const = 0;
  /* the checker's monoOK sign test for a recorded direction: inc: d/dx_i >= 0, else <= 0 */
  virtual bool mono_ok(const double *box, uint32_t i, bool inc, void *R) const {
    int s = mono_sign(box, i, R); return inc ? s > 0 : s < 0;
  }
};
AtomEval *make_atom_cpu(const Problem &P);

struct OptsV {
  int maxDepth = 0; uint64_t maxBoxes = 0; uint64_t faceCap = 128; bool mono = true;
  int threads = 0; int par = 6; uint64_t seqBoxes = 50000; bool verbose = false;
  /* campaign chunks (docs/Campaign.md): the search starts at depth l0 on the problem's box (the
     chunk's root); openLeaves: when the box budget is used up (or a box fails at the depth
     limit) outside a face search, the node becomes an "open" leaf (Bits symbol 2) instead of
     failing the search, so the result is a partial tree for the next pass */
  uint32_t l0 = 0; bool openLeaves = false;
  /* nodeBudget: maxBoxes counts the depth-first tree's nodes only, so the boxes of monotonicity
     face searches (at most faceCap each) do not use up the budget (campaign `budget nodes`) */
  bool nodeBudget = false;
};
struct StatsV { uint64_t boxes = 0, nodes = 0, leaves = 0, cen = 0, q2 = 0, mono = 0, open = 0; std::vector<uint64_t> perAtom; };
/* 0: ok (hex set), 1: no certificate */
int search_v4(const Problem4 &P, const OptsV &o, std::string &hex, StatsV &st);
/* the same search's preorder bits: 0, 1, and 2 = open leaf (o.openLeaves; campaign.cpp) */
int search_v4_raw(const Problem4 &P, const OptsV &o, std::vector<uint8_t> &bits, StatsV &st);
/* Breadth-first format-4 search (batch leaf tests per level and atom): gpu = true: one GPU
   engine per atom (Engine::leaf_batch, JIT, fp64), else CPU threads. Monotonicity nodes (o.mono)
   on CPU threads after each level's leaf tests, with the depth-first search's face search. Same
   tree (and certificate) as search_v4's sequential search. engName gets the engine used. */
int search_v4_bfs(const Problem4 &P, const OptsV &o, bool gpu, std::string &hex, StatsV &st,
                  std::string &engName, double &batchSecs);
