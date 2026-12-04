// Print every row (prefix; least offset of its translation class) in the numerical enumeration with
// the rank of the targets modulo the affine functions and the rank of the relative closure.
// usage: rows_list <prefix_file>
#include "common.h"

int main(int argc, char **argv) {
  if (argc < 2) return 2;
  init_tables();
  FILE *f = fopen(argv[1], "r");
  if (!f) {
    perror("fopen");
    return 1;
  }
  int L[8];
  while (fscanf(f, "%d %d %d %d %d %d", &L[0], &L[1], &L[2], &L[3], &L[4], &L[5]) == 6) {
    L[6] = 1;
    L[7] = 16;
    for (int s = 0; s < 256; s++) {
      bool least = false;
      int img = 0;
      TT X = domain_of(L, s, &img, &least);
      if (!least) continue;
      Result r = closure_rel(X, g_coords, g_targets);
      printf("%d %d %d %d %d %d %d %d %d %d %d\n", L[0], L[1], L[2], L[3], L[4], L[5], s, r.rt, r.rc, r.points, img);
    }
  }
  fclose(f);
  return 0;
}
