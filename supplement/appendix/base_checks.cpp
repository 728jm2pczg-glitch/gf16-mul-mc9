// One-layer lower bound, restriction counts and the nine-gate construction
// for the field GF(2)[t]/(t^4+t+1).
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <vector>
using namespace std;
vector<array<int, 3>> three_spaces;
bool has_rank_two[1024];

int field_product[16][16], determinant[256][256], trace_pairing[256][256];
int mul(int a, int b) {
  int z = 0;
  while (b) {
    if (b & 1)
      z ^= a;
    b >>= 1;
    a <<= 1;
    if (a & 16)
      a ^= 19;
  }
  return z;
}
int tr(int a) {
  int x = a;
  for (int i = 0; i < 3; i++) {
    a = field_product[a][a];
    x ^= a;
  }
  return x;
}
struct Basis {
  int a[16] = {}, n = 0;
  bool add(int x) {
    while (x) {
      int k = 31 - __builtin_clz(x);
      if (a[k])
        x ^= a[k];
      else {
        a[k] = x;
        n++;
        return true;
      }
    }
    return false;
  }
};
int wedge(int a, int b, int n) {
  int p = 0, k = 0;
  for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++, k++)
      p |= (((a >> i & 1) * (b >> j & 1)) ^ ((a >> j & 1) * (b >> i & 1))) << k;
  return p;
}
// Enumerate each binary three-space once using its lexicographically
// smallest basis.
void enumerate_three_spaces() {
  for (int a = 1; a < 256; a++)
    for (int b = a + 1; b < 256; b++)
      if ((a ^ b) > b)
        for (int c = b + 1; c < 256; c++) {
          if (c == (a ^ b) || (a ^ c) < c || (b ^ c) < c || (a ^ b ^ c) < c)
            continue;
          three_spaces.push_back({a, b, c});
        }
}
// On the common kernel of three normals, can rank-two forms in the
// four-dimensional target span the target? The fourth polar form is zero.
bool degenerate_passes(array<int, 3> N) {
  Basis hb;
  int H[5], h = 0;
  for (int x = 1; x < 256 && h < 5; x++)
    if (!trace_pairing[x][N[0]] && !trace_pairing[x][N[1]] &&
        !trace_pairing[x][N[2]] && hb.add(x))
      H[h++] = x;
  if (h != 5)
    abort();
  int W[16] = {}, k = 0;
  for (int i = 0; i < 5; i++)
    for (int j = i + 1; j < 5; j++, k++) {
      int d = determinant[H[i]][H[j]];
      for (int c = 1; c < 16; c++)
        W[c] |= (__builtin_parity(c & d)) << k;
    }
  Basis wb;
  for (int q : W)
    wb.add(q);
  if (wb.n != 4)
    abort();
  Basis rb;
  for (int q : W)
    if (has_rank_two[q])
      rb.add(q);
  return rb.n == 4;
}
long long multisets = 0, valid_multisets = 0;
int minimum_weight_four_count = 16;
int weights[16] = {};
// Enumerate sorted multisets of eight nonzero coefficient columns.
void enumerate_column_multisets(int j, int lo) {
  if (j == 8) {
    multisets++;
    int n = 0;
    for (int c = 1; c < 16; c++) {
      if (weights[c] < 4)
        return;
      n += weights[c] == 4;
    }
    valid_multisets++;
    minimum_weight_four_count = min(minimum_weight_four_count, n);
    return;
  }
  for (int w = lo; w < 16; w++) {
    for (int c = 1; c < 16; c++)
      weights[c] += __builtin_parity(c & w);
    enumerate_column_multisets(j + 1, w);
    for (int c = 1; c < 16; c++)
      weights[c] -= __builtin_parity(c & w);
  }
}
int inv(int x) {
  for (int y = 1; y < 16; y++)
    if (field_product[x][y] == 1)
      return y;
  abort();
}
int main() {
  for (int a = 0; a < 16; a++)
    for (int b = 0; b < 16; b++)
      field_product[a][b] = mul(a, b);
  for (int a = 0; a < 256; a++)
    for (int b = 0; b < 256; b++) {
      determinant[a][b] =
          field_product[a & 15][b >> 4] ^ field_product[a >> 4][b & 15];
      trace_pairing[a][b] =
          tr(field_product[a & 15][b & 15] ^ field_product[a >> 4][b >> 4]);
    }
  for (int a = 1; a < 32; a++)
    for (int b = a + 1; b < 32; b++)
      has_rank_two[wedge(a, b, 5)] = true;
  // A participating rank-two summand must satisfy two trace equations.
  int maximum_participation = 0;
  for (int w = 1; w < 16; w++)
    for (int z = 0; z < 16; z++) {
      int n = 0;
      for (int c = 1; c < 16; c++)
        n += (tr(field_product[w][c]) && tr(field_product[z][inv(c)]));
      maximum_participation = max(maximum_participation, n);
    }
  enumerate_column_multisets(0, 1);
  printf("one-level: multisets %lld, valid %lld, min weight-4 words %d, max "
         "participation %d\n",
         multisets, valid_multisets, minimum_weight_four_count,
         maximum_participation);
  if (multisets != 319770 || valid_multisets != 15 ||
      minimum_weight_four_count * 4 <= 8 * maximum_participation)
    abort();
  // Nontrivial ratios modulo basis changes in a binary plane.
  set<int> classes;
  for (int t : {2, 4, 6}) {
    set<int> s = {t,
                  t ^ 1,
                  inv(t),
                  inv(t ^ 1),
                  field_product[t][inv(t ^ 1)],
                  field_product[t ^ 1][inv(t)]};
    for (int x : s)
      if (!classes.insert(x).second)
        abort();
    printf("collinear class %d size %zu\n", t, s.size());
  }
  if (classes.size() != 14)
    abort();
  enumerate_three_spaces();
  int count = 0, collinear = 0;
  for (auto N : three_spaces) {
    bool q = degenerate_passes(N),
         col = !determinant[N[0]][N[1]] && !determinant[N[0]][N[2]];
    if (q != col)
      abort();
    count += q;
    collinear += col;
  }
  printf("degenerate fourth gate: %zu restrictions, good=%d collinear=%d\n",
         three_spaces.size(), count, collinear);
  if (three_spaces.size() != 97155 || count != 255)
    abort();
  // 9-AND construction: F4 tower with u^2=u+1, theta^2=A+B theta.
  int u = 0;
  for (int i = 2; i < 16; i++)
    if (field_product[i][i] == (i ^ 1)) {
      u = i;
      break;
    }
  if (!u)
    abort();
  int elems[4] = {0, 1, u, u ^ 1}, t = 2;
  while (find(elems, elems + 4, t) != elems + 4)
    t++;
  int A = -1, B = -1;
  for (int a : elems)
    for (int b : elems)
      if ((a ^ field_product[b][t]) == field_product[t][t]) {
        A = a;
        B = b;
      }
  if (A < 0)
    abort();
  int decomp[16][2];
  for (int a : elems)
    for (int b : elems) {
      int x = a ^ field_product[t][b];
      decomp[x][0] = a;
      decomp[x][1] = b;
    }
  auto mult4 = [&](int x, int y) {
    int a = find(elems, elems + 4, x) - elems,
        b = find(elems, elems + 4, y) - elems;
    int p0 = (a & 1) * (b & 1), p1 = (a >> 1) * (b >> 1),
        p2 = __builtin_parity(a) * __builtin_parity(b);
    return elems[(p0 ^ p1) | ((p2 ^ p0) << 1)];
  };
  for (int x = 0; x < 16; x++)
    for (int y = 0; y < 16; y++) {
      int a = decomp[x][0], b = decomp[x][1], c = decomp[y][0],
          d = decomp[y][1];
      int p = mult4(a, c), q = mult4(b, d), r = mult4(a ^ b, c ^ d);
      int v = p ^ field_product[A][q] ^
              field_product[t][r ^ p ^ q ^ field_product[B][q]];
      if (v != field_product[x][y])
        abort();
    }
  printf("9-AND upper bound: u=%d theta=%d A=%d B=%d; 256 inputs PASS\n", u, t,
         A, B);
}
