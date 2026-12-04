// Truth tables and relative closure for rows with three target directions.
// Coordinate conventions:
//   z = x + 16*y (x, y in F16, polynomial basis, modulus t^4+t+1)
//   normal n  ->  linear functional  z |-> Tr(n_x * x + n_y * y),  n = n_x + 16*n_y
//   a prefix line gives six normals (three pairs); the fourth pair is (1, 16)
//   offset s: pair number i must avoid the two-bit pattern (bit 2i, bit 2i+1) of s
#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <vector>

struct TT {
  uint64_t w[4];
  bool zero() const { return !(w[0] | w[1] | w[2] | w[3]); }
};
static inline TT tand(const TT &a, const TT &b) { return TT{{a.w[0] & b.w[0], a.w[1] & b.w[1], a.w[2] & b.w[2], a.w[3] & b.w[3]}}; }
static inline TT txor(const TT &a, const TT &b) { return TT{{a.w[0] ^ b.w[0], a.w[1] ^ b.w[1], a.w[2] ^ b.w[2], a.w[3] ^ b.w[3]}}; }
static inline TT tandn(const TT &a, const TT &b) { return TT{{a.w[0] & ~b.w[0], a.w[1] & ~b.w[1], a.w[2] & ~b.w[2], a.w[3] & ~b.w[3]}}; }
static inline bool teq(const TT &a, const TT &b) { return a.w[0] == b.w[0] && a.w[1] == b.w[1] && a.w[2] == b.w[2] && a.w[3] == b.w[3]; }
static inline bool tless(const TT &a, const TT &b) {
  for (int k = 3; k >= 0; k--)
    if (a.w[k] != b.w[k]) return a.w[k] < b.w[k];
  return false;
}
static inline void tset(TT &a, int i) { a.w[i >> 6] |= 1ULL << (i & 63); }
static inline bool tget(const TT &a, int i) { return (a.w[i >> 6] >> (i & 63)) & 1; }
static inline int tpop(const TT &a) {
  return __builtin_popcountll(a.w[0]) + __builtin_popcountll(a.w[1]) + __builtin_popcountll(a.w[2]) + __builtin_popcountll(a.w[3]);
}
static inline int ttop(const TT &a) {
  for (int k = 3; k >= 0; k--)
    if (a.w[k]) return 64 * k + 63 - __builtin_clzll(a.w[k]);
  return -1;
}
struct TTLess {
  bool operator()(const TT &a, const TT &b) const { return tless(a, b); }
};

// Echelon basis over F2 for 256-bit vectors, keyed by the top set bit.
struct Ech {
  TT row[256];
  bool has[256];
  int n;
  Ech() { clear(); }
  void clear() {
    for (bool &h : has) h = false;
    n = 0;
  }
  // Remainder used for membership only (zero iff v is in the span).
  TT reduce(TT v) const {
    for (;;) {
      int t = ttop(v);
      if (t < 0 || !has[t]) return v;
      v = txor(v, row[t]);
    }
  }
  bool contains(const TT &v) const { return reduce(v).zero(); }
  bool insert(const TT &v) {
    TT r = reduce(v);
    int t = ttop(r);
    if (t < 0) return false;
    row[t] = r;
    has[t] = true;
    n++;
    return true;
  }
  // Canonical representative of v modulo the span: clears every pivot position.
  TT canon(TT v) const {
    for (int t = 255; t >= 0; t--)
      if (has[t] && tget(v, t)) v = txor(v, row[t]);
    return v;
  }
};

static int GM[16][16];
static int TRC[16];
static int gmul_slow(int a, int b) {
  int r = 0;
  for (int i = 0; i < 4; i++)
    if ((b >> i) & 1) r ^= a << i;
  for (int i = 6; i >= 4; i--)
    if ((r >> i) & 1) r ^= 0x13 << (i - 4);
  return r;
}
static void init_field() {
  for (int a = 0; a < 16; a++)
    for (int b = 0; b < 16; b++) GM[a][b] = gmul_slow(a, b);
  for (int a = 0; a < 16; a++) {
    int s = 0, x = a;
    for (int k = 0; k < 4; k++) {
      s ^= x;
      x = GM[x][x];
    }
    TRC[a] = s;
  }
}
static inline int pairing(int n, int z) { return TRC[GM[n & 15][z & 15] ^ GM[n >> 4][z >> 4]]; }

static std::vector<TT> g_coords, g_targets;
static void init_tables() {
  init_field();
  g_coords.assign(8, TT{{0, 0, 0, 0}});
  g_targets.assign(4, TT{{0, 0, 0, 0}});
  for (int z = 0; z < 256; z++) {
    for (int j = 0; j < 8; j++)
      if ((z >> j) & 1) tset(g_coords[j], z);
    int prod = GM[z & 15][z >> 4];
    for (int j = 0; j < 4; j++)
      if ((prod >> j) & 1) tset(g_targets[j], z);
  }
}

struct Result {
  int dimBase;  // dim of the base space (constant included)
  int rt;       // dim((base + targets) / base)
  int rc;       // dim(closure / base)
  int points;   // |X|
};

static long long g_products = 0;

// Least space V containing base = span(1_X, extra generators restricted to X) and closed under pointwise
// products that land in T = base + span(targets restricted to X).
// Products are taken once per 2-dim subspace of V modulo the constant: adding the constant to a factor or
// replacing v by u+v changes u*v by an element of V (u*u = u), so nothing is lost.
static Result closure_rel(const TT &X, const std::vector<TT> &baseGens, const std::vector<TT> &targets) {
  static Ech ET, EV;
  ET.clear();
  EV.clear();
  Result res{0, 0, 0, tpop(X)};
  if (X.zero()) return res;
  EV.insert(X);
  ET.insert(X);
  std::vector<TT> gens;
  for (const TT &c : baseGens) {
    TT v = tand(c, X);
    if (EV.insert(v)) {
      ET.insert(v);
      gens.push_back(v);
    }
  }
  res.dimBase = EV.n;
  for (const TT &t : targets) ET.insert(tand(t, X));
  res.rt = ET.n - res.dimBase;
  std::vector<TT> U;
  for (;;) {
    int k = (int)gens.size();
    int sz = 1 << k;
    U.assign(sz, TT{{0, 0, 0, 0}});
    for (int m = 1; m < sz; m++) U[m] = txor(U[m & (m - 1)], gens[__builtin_ctz(m)]);
    bool grew = false;
    for (int i = 1; i < sz; i++)
      for (int j = i + 1; j < sz; j++) {
        if ((i ^ j) < j) continue;
        TT p = tand(U[i], U[j]);
        g_products++;
        if (!ET.contains(p)) continue;
        if (EV.insert(p)) {
          gens.push_back(p);
          grew = true;
        }
      }
    if (!grew) break;
  }
  res.rc = EV.n - res.dimBase;
  return res;
}

// Naive variant for cross-checks: every unordered pair of ALL elements of V, constant included.
static Result closure_rel_naive(const TT &X, const std::vector<TT> &baseGens, const std::vector<TT> &targets) {
  Ech ET, EV;
  Result res{0, 0, 0, tpop(X)};
  if (X.zero()) return res;
  std::vector<TT> gens;
  EV.insert(X);
  ET.insert(X);
  gens.push_back(X);
  for (const TT &c : baseGens) {
    TT v = tand(c, X);
    if (EV.insert(v)) {
      ET.insert(v);
      gens.push_back(v);
    }
  }
  res.dimBase = EV.n;
  for (const TT &t : targets) ET.insert(tand(t, X));
  res.rt = ET.n - res.dimBase;
  for (;;) {
    int k = (int)gens.size();
    int sz = 1 << k;
    std::vector<TT> U(sz, TT{{0, 0, 0, 0}});
    for (int m = 1; m < sz; m++) U[m] = txor(U[m & (m - 1)], gens[__builtin_ctz(m)]);
    bool grew = false;
    for (int i = 1; i < sz; i++)
      for (int j = i; j < sz; j++) {
        TT p = tand(U[i], U[j]);
        if (!ET.contains(p)) continue;
        if (EV.insert(p)) {
          gens.push_back(p);
          grew = true;
        }
      }
    if (!grew) break;
  }
  res.rc = EV.n - res.dimBase;
  return res;
}

// Domain of a row: every pair (L[2i], L[2i+1]) avoids the two-bit pattern number i of s.
static TT domain_of(const int L[8], int s, int *imgsize_out = nullptr, bool *least_out = nullptr) {
  int J[256];
  bool inimg[256] = {false};
  for (int z = 0; z < 256; z++) {
    int v = 0;
    for (int j = 0; j < 8; j++) v |= pairing(L[j], z) << j;
    J[z] = v;
    inimg[v] = true;
  }
  if (imgsize_out) {
    int c = 0;
    for (bool b : inimg) c += b;
    *imgsize_out = c;
  }
  if (least_out) {
    bool least = true;
    for (int v = 0; v < 256; v++)
      if (inimg[v] && (s ^ v) < s) least = false;
    *least_out = least;
  }
  TT X{{0, 0, 0, 0}};
  for (int z = 0; z < 256; z++) {
    int t = J[z] ^ s;
    bool ok = true;
    for (int blk = 0; blk < 4; blk++)
      if (((t >> (2 * blk)) & 3) == 0) ok = false;
    if (ok) tset(X, z);
  }
  return X;
}

static inline int parity8(int v) { return __builtin_parity((unsigned)v); }
// Truth table of the linear form with coefficient vector n over the coordinates z_0..z_7.
static TT linear_form(int n) {
  TT t{{0, 0, 0, 0}};
  for (int z = 0; z < 256; z++)
    if (parity8(n & z)) tset(t, z);
  return t;
}
