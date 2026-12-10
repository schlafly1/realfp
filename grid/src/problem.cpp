#include "grid.hpp"
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include <sstream>
#include <fstream>

static double from_hex(const std::string &s, bool &ok) {
  char *e = nullptr;
  unsigned long long u = strtoull(s.c_str(), &e, 16);
  ok = ok && e && *e == 0 && !s.empty();
  double x; memcpy(&x, &u, 8); return x;
}

/* Format (written by the `interval_grid` tactic; whitespace separated):
     realfp-grid-problem 1      (or 2: `interval_grid (taylor := true)`, see below)
     d <d>
     box <lo bits> <hi bits>        (d lines; binary64 bit patterns in hex)
     goal le|ge <c bits>
     consts <m>   then m lines <lo bits> <hi bits>
     tape <n>     then n lines <op> <a> <b>
   Version 2 adds (RealFPGridNative/TM.lean, problemTextT):
     outs <d+1>   the registers of f, d/dx_0 f, ..., d/dx_{d-1} f
     conds <k>    then k lines <kind> <register> (0: positive, 1: nonzero, 2: never)
   Version 3 (RealFPGridNative/TM2.lean, problemTextQ) has outs <1+d+d*d> (then the Hessian
   registers, row-major), econds <e> before conds (the first e conditions are those of f, the rest
   those of the partial derivatives), and after the conditions q2consts <6 bits> (unused here).
   Lines starting with # are comments. */
bool read_problem(const char *path, Problem &P, std::string &err) {
  std::ifstream f(path, std::ios::binary);
  if (!f) { err = std::string("cannot open ") + path; return false; }
  std::stringstream ss; ss << f.rdbuf();
  std::string text = ss.str();
  uint64_t h = 14695981039346656037ull;   /* FNV-1a offset basis (as `RealFP.Grid.Tac.fnv`) */
  for (unsigned char ch : text) { h ^= ch; h *= 1099511628211ull; }
  P.fnv = h;
  std::istringstream in(text);
  std::string line, tok;
  std::vector<std::string> t;
  while (std::getline(in, line)) {
    if (!line.empty() && line[0] == '#') continue;
    std::istringstream ls(line);
    while (ls >> tok) t.push_back(tok);
  }
  size_t i = 0; bool ok = true;
  auto next = [&]() -> std::string { if (i < t.size()) return t[i++]; ok = false; return ""; };
  if (next() != "realfp-grid-problem") { err = "not a realfp-grid problem file"; return false; }
  std::string ver = next();
  if (ver != "1" && ver != "2" && ver != "3") { err = "unknown problem file version " + ver + " (this tool reads 1, 2 and 3)"; return false; }
  P.fmt3 = ver == "3";
  P.fmt2 = ver == "2" || P.fmt3;
  if (next() != "d") { err = "expected d"; return false; }
  P.d = (uint32_t)atoi(next().c_str());
  if (P.d == 0 || P.d > RFG_MAXD) { err = "d must be 1.." + std::to_string(RFG_MAXD); return false; }
  for (uint32_t j = 0; j < P.d; j++) {
    if (next() != "box") { err = "expected box"; return false; }
    P.lo[j] = from_hex(next(), ok); P.hi[j] = from_hex(next(), ok);
  }
  if (next() != "goal") { err = "expected goal"; return false; }
  std::string g = next();
  if (g == "le") P.upper = true; else if (g == "ge") P.upper = false; else { err = "goal le|ge"; return false; }
  P.c = from_hex(next(), ok);
  if (next() != "consts") { err = "expected consts"; return false; }
  int m = atoi(next().c_str());
  for (int j = 0; j < m; j++) { P.k.push_back(from_hex(next(), ok)); P.k.push_back(from_hex(next(), ok)); }
  if (next() != "tape") { err = "expected tape"; return false; }
  int n = atoi(next().c_str());
  if (n <= 0 || n > RFG_MAXT) { err = "tape length must be 1.." + std::to_string(RFG_MAXT); return false; }
  for (int j = 0; j < 3 * n; j++) P.code.push_back((uint32_t)strtoul(next().c_str(), nullptr, 10));
  if (P.fmt2) {
    /* outs d+1 <registers>   conds k <kind register>... */
    if (next() != "outs") { err = "expected outs"; return false; }
    int no = atoi(next().c_str());
    int want = P.fmt3 ? 1 + (int)P.d + (int)(P.d * P.d) : (int)P.d + 1;
    if (no != want) { err = "outs must list d + 1 (version 3: 1 + d + d^2) registers"; return false; }
    for (int j = 0; j < no; j++) P.outs.push_back((uint32_t)strtoul(next().c_str(), nullptr, 10));
    int ne = 0;
    if (P.fmt3) {
      if (next() != "econds") { err = "expected econds"; return false; }
      ne = atoi(next().c_str());
    }
    if (next() != "conds") { err = "expected conds"; return false; }
    int nc = atoi(next().c_str());
    if (nc < 0 || nc > RFG_MAXT) { err = "bad conds"; return false; }
    if (P.fmt3 && (ne < 0 || ne > nc)) { err = "bad econds"; return false; }
    P.necond = (uint32_t)ne;
    for (int j = 0; j < 2 * nc; j++) P.conds.push_back((uint32_t)strtoul(next().c_str(), nullptr, 10));
    if (P.fmt3) {
      if (next() != "q2consts") { err = "expected q2consts"; return false; }
      for (int j = 0; j < 6; j++) next();
    }
    for (uint32_t r : P.outs) if (r >= (uint32_t)n) { err = "bad output register"; return false; }
    for (int j = 0; j < nc; j++)
      if (P.conds[2 * j] > 2 || P.conds[2 * j + 1] >= (uint32_t)n) { err = "bad condition"; return false; }
  } else P.outs.push_back((uint32_t)n - 1);
  if (!ok) { err = "malformed problem file"; return false; }
  for (int k = 0; k < n; k++) {
    uint32_t op = P.code[3 * k], a = P.code[3 * k + 1], b = P.code[3 * k + 2];
    if (op > 12 || (op == 1 && a >= (uint32_t)m) || (op >= 2 && op <= 12 && a >= (uint32_t)k) ||
        (((op >= 2 && op <= 4) || op == 7 || op == 12) && b >= (uint32_t)k) || (op == 9 && b > 13)) {
      err = "bad tape instruction"; return false;
    }
  }
  return true;
}

/* Version 4 (RealFPGridNative/Disj.lean, problemTextV; `interval_grid` on a disjunction or with
   (mono := true)):
     realfp-grid-problem 4
     d <d>   box <lo> <hi> (d lines)
     atoms <k>
     then per atom: goal le|ge <c bits>   ord <n>   consts <m> ...   tape <n> ...
                    outs <d+1 (ord < 2) or 1+d+d^2 (ord >= 2)> <registers>
                    econds <e>   conds <k> <kind register>...
   (ord < 2: every condition is one of f; ord >= 2: the first e are those of f.) */
bool is_problem4(const char *path) {
  std::ifstream f(path, std::ios::binary);
  std::string a, b;
  if (!(f >> a >> b)) return false;
  return a == "realfp-grid-problem" && b == "4";
}

bool read_problem4(const char *path, Problem4 &P, std::string &err) {
  std::ifstream f(path, std::ios::binary);
  if (!f) { err = std::string("cannot open ") + path; return false; }
  std::stringstream ss; ss << f.rdbuf();
  std::string text = ss.str();
  uint64_t h = 14695981039346656037ull;
  for (unsigned char ch : text) { h ^= ch; h *= 1099511628211ull; }
  P.fnv = h;
  std::istringstream in(text);
  std::string line, tok;
  std::vector<std::string> t;
  while (std::getline(in, line)) {
    if (!line.empty() && line[0] == '#') continue;
    std::istringstream ls(line);
    while (ls >> tok) t.push_back(tok);
  }
  size_t i = 0; bool ok = true;
  auto next = [&]() -> std::string { if (i < t.size()) return t[i++]; ok = false; return ""; };
  if (next() != "realfp-grid-problem" || next() != "4") { err = "not a version-4 problem file"; return false; }
  if (next() != "d") { err = "expected d"; return false; }
  P.d = (uint32_t)atoi(next().c_str());
  if (P.d == 0 || P.d > RFG_MAXD) { err = "d must be 1.." + std::to_string(RFG_MAXD); return false; }
  P.ds = P.d;
  if (i < t.size() && t[i] == "split") {   /* optional: parameters x_ds .. x_{d-1} */
    next();
    int s = atoi(next().c_str());
    if (s <= 0 || (uint32_t)s > P.d) { err = "split must be 1..d"; return false; }
    P.ds = (uint32_t)s;
  }
  P.sr = 0;
  if (i < t.size() && t[i] == "splitrule") {   /* optional: format 4c (problemTextV sr = 1) */
    next();
    std::string r = next();
    if (r == "widest") P.sr = 1;
    else if (r != "rotate") { err = "splitrule must be rotate or widest"; return false; }
  }
  for (uint32_t j = 0; j < P.d; j++) {
    if (next() != "box") { err = "expected box"; return false; }
    P.lo[j] = from_hex(next(), ok); P.hi[j] = from_hex(next(), ok);
  }
  if (next() != "atoms") { err = "expected atoms"; return false; }
  int na = atoi(next().c_str());
  if (na <= 0 || na > RFG_MAXATOMS) { err = "atoms must be 1.." + std::to_string(RFG_MAXATOMS); return false; }
  for (int a = 0; a < na; a++) {
    Problem A; A.d = P.d; A.fmt2 = true; A.fnv = P.fnv;
    for (uint32_t j = 0; j < P.d; j++) { A.lo[j] = P.lo[j]; A.hi[j] = P.hi[j]; }
    if (next() != "goal") { err = "expected goal"; return false; }
    std::string g = next();
    if (g == "le") A.upper = true; else if (g == "ge") A.upper = false; else { err = "goal le|ge"; return false; }
    A.c = from_hex(next(), ok);
    if (next() != "ord") { err = "expected ord"; return false; }
    uint32_t ord = (uint32_t)atoi(next().c_str());
    A.fmt3 = ord >= 2;
    if (next() != "consts") { err = "expected consts"; return false; }
    int m = atoi(next().c_str());
    if (m < 0) { err = "bad consts"; return false; }
    for (int j = 0; j < m; j++) { A.k.push_back(from_hex(next(), ok)); A.k.push_back(from_hex(next(), ok)); }
    if (next() != "tape") { err = "expected tape"; return false; }
    int n = atoi(next().c_str());
    if (n <= 0 || n > RFG_MAXT) { err = "tape length must be 1..65536"; return false; }
    for (int j = 0; j < 3 * n; j++) A.code.push_back((uint32_t)strtoul(next().c_str(), nullptr, 10));
    if (next() != "outs") { err = "expected outs"; return false; }
    int no = atoi(next().c_str());
    int want = A.fmt3 ? 1 + (int)P.d + (int)(P.d * P.d) : (int)P.d + 1;
    if (no != want) { err = "outs: d + 1 (ord < 2) or 1 + d + d^2 registers"; return false; }
    for (int j = 0; j < no; j++) A.outs.push_back((uint32_t)strtoul(next().c_str(), nullptr, 10));
    if (next() != "econds") { err = "expected econds"; return false; }
    int ne = atoi(next().c_str());
    if (next() != "conds") { err = "expected conds"; return false; }
    int nc = atoi(next().c_str());
    if (nc < 0 || nc > RFG_MAXT || ne < 0 || ne > nc) { err = "bad conds"; return false; }
    A.necond = (uint32_t)ne;
    for (int j = 0; j < 2 * nc; j++) A.conds.push_back((uint32_t)strtoul(next().c_str(), nullptr, 10));
    if (!ok) { err = "malformed problem file"; return false; }
    for (uint32_t r : A.outs) if (r >= (uint32_t)n) { err = "bad output register"; return false; }
    for (int j = 0; j < nc; j++)
      if (A.conds[2 * j] > 2 || A.conds[2 * j + 1] >= (uint32_t)n) { err = "bad condition"; return false; }
    for (int k = 0; k < n; k++) {
      uint32_t op = A.code[3 * k], x = A.code[3 * k + 1], y = A.code[3 * k + 2];
      if (op > 12 || (op == 1 && x >= (uint32_t)m) || (op >= 2 && op <= 12 && x >= (uint32_t)k) ||
          (((op >= 2 && op <= 4) || op == 7 || op == 12) && y >= (uint32_t)k) || (op == 9 && y > 13)) {
        err = "bad tape instruction"; return false;
      }
    }
    P.atoms.push_back(std::move(A));
    P.ord.push_back(ord);
  }
  if (!ok) { err = "malformed problem file"; return false; }
  return true;
}
