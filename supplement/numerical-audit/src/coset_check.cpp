// Independent recount of the "product coset" figures for single rows.
//
// Row = (six normals; offset). Domain X as in common.h. A = affine functions on X, T = A + four product bits.
// A candidate for the fifth AND is h = u*v with u, v in A. Modulo A it depends only on the plane spanned by
// the linear parts of u and v, so the candidates are the classes {L_i * L_j restricted to X} mod A over all
// 10,795 planes of linear forms. For every nonzero class h:
//   B = A + <h>,  closure of B under products that land in T + B,  "additional directions" = dim(closure / B).
//
// usage: coset_check L0 L1 L2 L3 L4 L5 offset [naive_stride] [list]
//   naive_stride > 0: every naive_stride-th class is recomputed with the naive closure and compared
//   list: print every class with a nonzero number of additional directions
#include "common.h"

int main(int argc, char **argv) {
  if (argc < 8) {
    fprintf(stderr, "usage: coset_check L0 L1 L2 L3 L4 L5 offset [naive_stride] [list]\n");
    return 2;
  }
  init_tables();
  int L[8];
  for (int i = 0; i < 6; i++) L[i] = atoi(argv[1 + i]);
  L[6] = 1;
  L[7] = 16;
  int s = atoi(argv[7]);
  int naive_stride = argc > 8 ? atoi(argv[8]) : 0;
  bool list = argc > 9;
  int img = 0;
  bool least = false;
  TT X = domain_of(L, s, &img, &least);
  Result base = closure_rel(X, g_coords, g_targets);
  printf("row %d %d %d %d %d %d ; offset %d : |X|=%d |im J|=%d least_offset=%d dimA=%d rank(T/A)=%d closure_rank=%d\n", L[0], L[1],
         L[2], L[3], L[4], L[5], s, base.points, img, (int)least, base.dimBase, base.rt, base.rc);

  // A and T as echelon bases
  Ech EA, ET;
  EA.insert(X);
  for (const TT &c : g_coords) EA.insert(tand(c, X));
  for (int t = 0; t < 256; t++)
    if (EA.has[t]) ET.insert(EA.row[t]);
  for (const TT &t : g_targets) ET.insert(tand(t, X));

  // classes of products of two linear forms modulo A
  std::vector<TT> LF(256);
  for (int n = 0; n < 256; n++) LF[n] = tand(linear_form(n), X);
  std::map<TT, long long, TTLess> classes;  // canonical remainder -> number of planes
  long long planes = 0, affine_planes = 0;
  for (int i = 1; i < 256; i++)
    for (int j = i + 1; j < 256; j++) {
      if ((i ^ j) < j) continue;
      planes++;
      TT p = EA.canon(tand(LF[i], LF[j]));
      if (p.zero()) {
        affine_planes++;
        continue;
      }
      classes[p]++;
    }
  std::map<long long, long long> mult;
  long long in_T = 0;
  for (auto &kv : classes) {
    mult[kv.second]++;
    if (ET.contains(kv.first)) in_T++;
  }
  printf("planes of linear forms: %lld ; planes whose product is affine on X: %lld ; nonzero classes: %zu ; classes inside T: %lld\n",
         planes, affine_planes, classes.size(), in_T);
  for (auto &kv : mult) printf("  classes hit by %lld plane(s): %lld\n", kv.first, kv.second);

  std::map<int, long long> add_hist, rt_hist;
  long long k = 0, naive_checked = 0, naive_mismatch = 0;
  g_products = 0;
  for (auto &kv : classes) {
    std::vector<TT> gens = g_coords;
    gens.push_back(kv.first);
    Result q = closure_rel(X, gens, g_targets);
    add_hist[q.rc]++;
    rt_hist[q.rt]++;
    if (list && q.rc != 0) {
      printf("  class with %d additional direction(s): planes=%lld popcount=%d  w=%016llx%016llx%016llx%016llx\n", q.rc, kv.second,
             tpop(kv.first), (unsigned long long)kv.first.w[3], (unsigned long long)kv.first.w[2], (unsigned long long)kv.first.w[1],
             (unsigned long long)kv.first.w[0]);
    }
    if (naive_stride > 0 && (k % naive_stride) == 0) {
      Result q2 = closure_rel_naive(X, gens, g_targets);
      naive_checked++;
      if (q2.rt != q.rt || q2.rc != q.rc || q2.dimBase != q.dimBase) naive_mismatch++;
    }
    k++;
  }
  for (auto &kv : rt_hist) printf("rank of targets modulo B = %d : %lld classes\n", kv.first, kv.second);
  for (auto &kv : add_hist) printf("additional directions = %d : %lld classes\n", kv.first, kv.second);
  printf("products tested: %lld ; naive cross-check: %lld classes recomputed, mismatches %lld\n", g_products, naive_checked,
         naive_mismatch);
  return 0;
}
