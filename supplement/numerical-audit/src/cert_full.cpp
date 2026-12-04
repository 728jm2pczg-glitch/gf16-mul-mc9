// Exhaustive existence test for certificates of the FORMAT checked by the Lean function `validate`
// (AllCases.lean), for every half-domain of every row with three target directions.
//
// Format: for base A' (affine functions on the half-domain X'), goals spanning
// T = A' + <three target bits>, a certificate names a space W = A' + U (U a set of target combinations) and a
// list of quartets (four points) such that
//   (1) every element of W has even parity on every quartet, and
//   (2) every element of T outside W takes the value 1 on exactly three points of some quartet.
// Because the indicator of X' and the eight coordinates lie in A', a quartet that can satisfy (2) for some
// element consists of four distinct points of X' with XOR zero (an affine 2-flat inside X').
// So a certificate exists for W iff the set of ALL 2-flats inside X' on which W is even satisfies (2).
// Conditions (1)+(2) force W to contain the relative closure W0, so the candidates are the subspaces
// U of F2^3 (coordinates: the three target directions modulo A') with U0 <= U < F2^3.
//
// usage: cert_full <prefix_file> <nproc> <idx> [verify_stride]
//   verify_stride > 0: on every verify_stride-th usable half, (a) recompute the answer for W0 by plain loops
//   over all elements, and (b) test every proper subspace that does NOT contain U0 (all must fail).
//
// Half-domains: X' = X with L_sel = side, for sel = 0..255 and side = 0/1 (sel = 0, side = 0 is X itself;
// sel = 0, side = 1 is empty). A nonempty half is "usable" when the three target directions stay independent
// modulo the affine functions on X' (rt = 3) and the relative closure misses at least one of them (rc < 3).
//
// Output lines:
//   UNUSABLE row s= sel= side= points= domain= dimA= rt= rc=      one line per nonempty half that is not usable
//   NC0 row s= sel= side= points= dimA= rc= flats= uncovered= bigger=
//                                    one line per usable half without a certificate for W = closure;
//                                    bigger = number of elements of the smallest U that works (2 or 4; 0 = none)
//   ROW ...                          only for a row in which some linear form has no half with a certificate
//   SUM ... / HIST ...               totals of this process
#include "common.h"

static uint64_t PAR[512][8];  // PAR[v]: bit m = parity(m & v), m in 0..511

struct Flat {
  unsigned char q[4];  // indices into pts
  unsigned char pi;    // parities of the three target directions on the flat
};

struct Half {
  int n;
  int pts[256];
  int aval[256];  // per point index: bit i = value of A'-basis function i
  int tval[256];  // per point index: bit j = value of target direction j
  int dA, rt, rc;
  int U0;         // subspace of F2^3 as bitmask over c = 0..7 (bit 0 always set); valid when rt == 3
  int consts[256];  // nonzero linear forms constant on the half, count in nconst
  int nconst;
  std::vector<Flat> flats;
};

static Ech EA, ET, EV;

static void analyse(const TT &X, Half &h) {
  h.n = 0;
  for (int z = 0; z < 256; z++)
    if (tget(X, z)) h.pts[h.n++] = z;
  EA.clear();
  ET.clear();
  EV.clear();
  std::vector<TT> abasis, gens, text, extras;
  EA.insert(X);
  ET.insert(X);
  EV.insert(X);
  abasis.push_back(X);
  for (const TT &c : g_coords) {
    TT v = tand(c, X);
    if (EA.insert(v)) {
      ET.insert(v);
      EV.insert(v);
      abasis.push_back(v);
      gens.push_back(v);
    }
  }
  h.dA = EA.n;
  for (const TT &t : g_targets) {
    TT v = tand(t, X);
    if (ET.insert(v)) text.push_back(v);
  }
  h.rt = (int)text.size();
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
        if (!ET.contains(p)) continue;
        if (EV.insert(p)) {
          gens.push_back(p);
          extras.push_back(p);
          grew = true;
        }
      }
    if (!grew) break;
  }
  h.rc = EV.n - h.dA;
  for (int q = 0; q < h.n; q++) {
    int a = 0, t = 0;
    for (int i = 0; i < h.dA; i++)
      if (tget(abasis[i], h.pts[q])) a |= 1 << i;
    for (int j = 0; j < h.rt; j++)
      if (tget(text[j], h.pts[q])) t |= 1 << j;
    h.aval[q] = a;
    h.tval[q] = t;
  }
  h.U0 = 1;
  if (h.rt == 3) {
    // coordinates of every closure generator in the target directions modulo A'
    for (const TT &p : extras) {
      int found = -1;
      for (int c = 0; c < 8; c++) {
        TT v = p;
        for (int j = 0; j < 3; j++)
          if ((c >> j) & 1) v = txor(v, text[j]);
        if (EA.contains(v)) {
          found = c;
          break;
        }
      }
      if (found < 0) {
        fprintf(stderr, "internal error: closure generator outside T\n");
        exit(3);
      }
      int nu = h.U0;
      for (int c = 0; c < 8; c++)
        if ((h.U0 >> c) & 1) nu |= 1 << (c ^ found);
      h.U0 = nu;
    }
    if (__builtin_popcount(h.U0) != (1 << h.rc)) {
      fprintf(stderr, "internal error: closure directions %d vs rc %d\n", __builtin_popcount(h.U0), h.rc);
      exit(3);
    }
  }
  // linear forms constant on the half: orthogonal to all differences of points
  h.nconst = 0;
  if (h.n > 0) {
    for (int f = 1; f < 256; f++) {
      bool ok = true;
      for (int q = 1; q < h.n && ok; q++)
        if (parity8(f & (h.pts[q] ^ h.pts[0]))) ok = false;
      if (ok) h.consts[h.nconst++] = f;
    }
  }
}

static void make_flats(Half &h) {
  h.flats.clear();
  static int idx[256];
  for (int z = 0; z < 256; z++) idx[z] = -1;
  for (int q = 0; q < h.n; q++) idx[h.pts[q]] = q;
  for (int i = 0; i < h.n; i++)
    for (int j = i + 1; j < h.n; j++)
      for (int k = j + 1; k < h.n; k++) {
        int d = h.pts[i] ^ h.pts[j] ^ h.pts[k];
        if (d <= h.pts[k]) continue;
        int l = idx[d];
        if (l < 0) continue;
        Flat f;
        f.q[0] = (unsigned char)i;
        f.q[1] = (unsigned char)j;
        f.q[2] = (unsigned char)k;
        f.q[3] = (unsigned char)l;
        f.pi = (unsigned char)(h.tval[i] ^ h.tval[j] ^ h.tval[k] ^ h.tval[l]);
        h.flats.push_back(f);
      }
}

// Does the set of all flats on which W = A' + U is even cover every element of T outside W?
// Elements of T outside W are t_c + a with c not in U (c in 1..7) and a in A' (2^dA elements).
static bool covers(const Half &h, int Umask, long long *unc_out = nullptr, long long *adm_out = nullptr) {
  int nbits = 1 << h.dA;
  int nw = (nbits + 63) / 64;
  uint64_t all[8];
  for (int w = 0; w < 8; w++) all[w] = 0;
  for (int w = 0; w < nw; w++) all[w] = (nbits >= 64 * (w + 1)) ? ~0ULL : ((1ULL << (nbits - 64 * w)) - 1);
  uint64_t unc[8][8];
  bool active[8];
  int remaining = 0;
  for (int c = 1; c < 8; c++) {
    active[c] = !((Umask >> c) & 1);
    if (active[c]) {
      remaining++;
      for (int w = 0; w < 8; w++) unc[c][w] = all[w];
    }
  }
  bool full = (unc_out != nullptr) || (adm_out != nullptr);  // no early exit when counts are wanted
  long long adm = 0;
  for (const Flat &f : h.flats) {
    bool ok = true;
    for (int u = 1; u < 8; u++)
      if (((Umask >> u) & 1) && parity8(u & f.pi)) ok = false;
    if (!ok) continue;
    adm++;
    if (!f.pi) continue;
    for (int c = 1; c < 8; c++) {
      if (!active[c]) continue;
      if (!parity8(c & f.pi)) continue;
      uint64_t acc = 0;
      const uint64_t *P0 = PAR[h.aval[f.q[0]]], *P1 = PAR[h.aval[f.q[1]]], *P2 = PAR[h.aval[f.q[2]]], *P3 = PAR[h.aval[f.q[3]]];
      uint64_t x0 = parity8(c & h.tval[f.q[0]]) ? ~0ULL : 0, x1 = parity8(c & h.tval[f.q[1]]) ? ~0ULL : 0;
      uint64_t x2 = parity8(c & h.tval[f.q[2]]) ? ~0ULL : 0, x3 = parity8(c & h.tval[f.q[3]]) ? ~0ULL : 0;
      for (int w = 0; w < nw; w++) {
        uint64_t b0 = P0[w] ^ x0, b1 = P1[w] ^ x1, b2 = P2[w] ^ x2, b3 = P3[w] ^ x3;
        uint64_t two = (b0 & b1) | (b2 & b3) | ((b0 | b1) & (b2 | b3));  // at least two ones; parity is odd, so exactly three
        unc[c][w] &= ~two;
        acc |= unc[c][w];
      }
      if (!acc && !full) {
        active[c] = false;
        remaining--;
      }
    }
    if (!remaining && !full) return true;
  }
  long long un = 0;
  for (int c = 1; c < 8; c++)
    if (!((Umask >> c) & 1))
      for (int w = 0; w < nw; w++) un += __builtin_popcountll(unc[c][w]);
  if (unc_out) *unc_out = un;
  if (adm_out) *adm_out = adm;
  return un == 0;
}

// Plain-loop recomputation (no bitsets): number of elements of T outside W that no admissible flat covers.
static long long uncovered_plain(const Half &h, int Umask) {
  long long un = 0;
  for (int c = 1; c < 8; c++) {
    if ((Umask >> c) & 1) continue;
    for (int a = 0; a < (1 << h.dA); a++) {
      bool hit = false;
      for (const Flat &f : h.flats) {
        bool ok = true;
        for (int u = 1; u < 8 && ok; u++)
          if (((Umask >> u) & 1) && parity8(u & f.pi)) ok = false;
        if (!ok) continue;
        int ones = 0;
        for (int t = 0; t < 4; t++) ones += parity8(c & h.tval[f.q[t]]) ^ parity8(a & h.aval[f.q[t]]);
        if (ones == 3) {
          hit = true;
          break;
        }
      }
      if (!hit) un++;
    }
  }
  return un;
}

int main(int argc, char **argv) {
  if (argc < 4) {
    fprintf(stderr, "usage: cert_full <prefix_file> <nproc> <idx> [verify_stride]\n");
    return 2;
  }
  int nproc = atoi(argv[2]), idx = atoi(argv[3]);
  long long vstride = argc > 4 ? atoll(argv[4]) : 0;
  init_tables();
  for (int v = 0; v < 512; v++)
    for (int w = 0; w < 8; w++) {
      uint64_t x = 0;
      for (int b = 0; b < 64; b++)
        if (__builtin_parity((unsigned)((64 * w + b) & v))) x |= 1ULL << b;
      PAR[v][w] = x;
    }
  // all subspaces of F2^3 as element bitmasks
  std::vector<int> subs;
  subs.push_back(1);
  for (int c = 1; c < 8; c++) subs.push_back(1 | (1 << c));
  for (int d = 1; d < 8; d++) {
    int m = 0;
    for (int c = 0; c < 8; c++)
      if (!parity8(c & d)) m |= 1 << c;
    subs.push_back(m);
  }
  std::vector<TT> LF(256);
  for (int n = 0; n < 256; n++) LF[n] = linear_form(n);
  FILE *f = fopen(argv[1], "r");
  if (!f) {
    perror("fopen");
    return 1;
  }
  long long line = 0, rows3 = 0;
  long long halves = 0, usable = 0, cert0 = 0, certAny = 0, certBigOnly = 0, certNone = 0;
  long long pairs_math = 0, pairs_c0 = 0, pairs_c = 0, pairs_total = 0;
  long long rows_full_math = 0, rows_full_c0 = 0, rows_full_c = 0;
  long long vchecked = 0, vmismatch = 0, vforeign = 0, vforeign_pass = 0;
  std::map<std::array<int, 4>, std::array<long long, 4>> hist;  // (points,dimA,rc,flats) -> usable, cert0, certAny, none
  static Half h;
  int L[8];
  while (fscanf(f, "%d %d %d %d %d %d", &L[0], &L[1], &L[2], &L[3], &L[4], &L[5]) == 6) {
    long long me = line++;
    if (me % nproc != idx) continue;
    L[6] = 1;
    L[7] = 16;
    for (int s = 0; s < 256; s++) {
      bool least = false;
      TT X = domain_of(L, s, nullptr, &least);
      if (!least) continue;
      Result r0 = closure_rel(X, g_coords, g_targets);
      if (r0.rt != 3) continue;
      rows3++;
      bool sm[256], s0[256], sc[256];
      for (int n = 0; n < 256; n++) sm[n] = s0[n] = sc[n] = false;
      for (int sel = 0; sel < 256; sel++)
        for (int c = 0; c < 2; c++) {
          if (sel == 0 && c == 1) continue;  // empty
          TT Xp = c ? tand(X, LF[sel]) : tandn(X, LF[sel]);
          if (Xp.zero()) continue;
          halves++;
          analyse(Xp, h);
          if (h.rt != 3 || h.rc >= 3) {
            printf("UNUSABLE %d %d %d %d %d %d s=%d sel=%d side=%d points=%d domain=%d dimA=%d rt=%d rc=%d\n", L[0], L[1], L[2], L[3],
                   L[4], L[5], s, sel, c, h.n, r0.points, h.dA, h.rt, h.rc);
            continue;
          }
          usable++;
          make_flats(h);
          bool ok0 = covers(h, h.U0);
          bool okAny = ok0;
          int usedSize = ok0 ? __builtin_popcount(h.U0) : 0;
          if (!ok0) {
            for (int U : subs) {
              if (U == h.U0 || (U & h.U0) != h.U0) continue;
              if (covers(h, U)) {
                okAny = true;
                usedSize = __builtin_popcount(U);
                break;
              }
            }
          }
          cert0 += ok0;
          certAny += okAny;
          certBigOnly += (!ok0 && okAny);
          certNone += !okAny;
          auto &hh = hist[{h.n, h.dA, h.rc, (int)h.flats.size()}];
          hh[0]++;
          hh[1] += ok0;
          hh[2] += okAny;
          hh[3] += !okAny;
          if (!ok0) {
            long long un = 0, adm = 0;
            covers(h, h.U0, &un, &adm);
            printf("NC0 %d %d %d %d %d %d s=%d sel=%d side=%d points=%d dimA=%d rc=%d flats=%zu uncovered=%lld bigger=%d\n", L[0], L[1],
                   L[2], L[3], L[4], L[5], s, sel, c, h.n, h.dA, h.rc, h.flats.size(), un, usedSize);
          }
          sm[0] = true;
          if (ok0) s0[0] = true;
          if (okAny) sc[0] = true;
          for (int t = 0; t < h.nconst; t++) {
            int n = h.consts[t];
            sm[n] = true;
            if (ok0) s0[n] = true;
            if (okAny) sc[n] = true;
          }
          if (vstride > 0 && (usable % vstride) == 0) {
            vchecked++;
            long long plain = uncovered_plain(h, h.U0);
            long long un = 0;
            covers(h, h.U0, &un, nullptr);
            if (plain != un || (plain == 0) != ok0) vmismatch++;
            for (int U : subs) {
              if ((U & h.U0) == h.U0) continue;
              vforeign++;
              if (covers(h, U)) vforeign_pass++;
            }
          }
        }
      int cm = 0, c0 = 0, cc = 0;
      for (int n = 0; n < 256; n++) {
        cm += sm[n];
        c0 += s0[n];
        cc += sc[n];
      }
      pairs_total += 256;
      pairs_math += cm;
      pairs_c0 += c0;
      pairs_c += cc;
      rows_full_math += (cm == 256);
      rows_full_c0 += (c0 == 256);
      rows_full_c += (cc == 256);
      if (cc != 256 || c0 != 256) {
        printf("ROW %d %d %d %d %d %d s=%d served_math=%d served_cert0=%d served_cert=%d missing_cert:", L[0], L[1], L[2], L[3], L[4], L[5], s,
               cm, c0, cc);
        for (int n = 0; n < 256; n++)
          if (!sc[n]) printf(" %d", n);
        printf(" ; missing_cert0:");
        for (int n = 0; n < 256; n++)
          if (!s0[n]) printf(" %d", n);
        printf("\n");
      }
    }
  }
  fclose(f);
  printf("SUM rows3=%lld halves=%lld usable=%lld cert0=%lld certAny=%lld certBigOnly=%lld certNone=%lld pairs=%lld pairs_math=%lld pairs_cert0=%lld pairs_cert=%lld rows_math=%lld rows_cert0=%lld rows_cert=%lld vchecked=%lld vmismatch=%lld vforeign=%lld vforeign_pass=%lld\n",
         rows3, halves, usable, cert0, certAny, certBigOnly, certNone, pairs_total, pairs_math, pairs_c0, pairs_c, rows_full_math, rows_full_c0,
         rows_full_c, vchecked, vmismatch, vforeign, vforeign_pass);
  for (auto &kv : hist)
    printf("HIST points=%d dimA=%d rc=%d flats=%d usable=%lld cert0=%lld certAny=%lld none=%lld\n", kv.first[0], kv.first[1], kv.first[2],
           kv.first[3], kv.second[0], kv.second[1], kv.second[2], kv.second[3]);
  return 0;
}
