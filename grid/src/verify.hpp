/* realfp-grid verify (verify.cpp) */
#pragma once
#include <stdint.h>
#include <string>
#include <vector>
#include "grid.hpp"

struct SubtreeInfo {
  uint32_t depth = 0;
  uint64_t bitOffset = 0;
  uint64_t bits = 0;
};

struct VOpts {
  const Problem *P = nullptr; const Problem4 *P4 = nullptr;
  bool replay = false, sealed = false;
  /* subtree-range slicing for single certificates (--depth K, --begin B, --end E, --count-subtrees) */
  bool hasDepth = false, countSubtrees = false, hasBegin = false, hasEnd = false;
  int depth = 0;
  int64_t begin = 0, end = 0;
  /* chunk files: collects the open leaves (depth, box) */
  std::vector<std::pair<uint32_t, std::vector<double>>> *openBoxes = nullptr;
  /* chunk files: collects the open leaves' paths (the chunk's root path + the top-tree path) */
  std::vector<std::string> *openPaths = nullptr;
};
struct VStats {
  int seal = 0; std::string sealMsg, kind, fnv, root; int fmt = 0;
  uint64_t splits = 0, leaves = 0, cen = 0, q2 = 0, mono = 0, open = 0, jobs = 0, topSplits = 0;
  uint64_t bits = 0, hexDigits = 0, missingBits = 0, extraDigits = 0; int maxDepth = 0;
  uint64_t subtreesTotal = 0, subtreesChecked = 0;
  std::vector<SubtreeInfo> subtrees;
  std::vector<uint64_t> perAtom;
};
/* 0 valid, 1 valid with open leaves, 2 IO, 3 rejected */
int verify_file(const std::string &path, const VOpts &o, VStats &st, std::string &msg);
/* the box and depth of a chunk path (the checker's split rule from the problem box) */
bool path_box(const Problem4 &P, const std::string &path, double *env, uint32_t &l, std::string &err);
