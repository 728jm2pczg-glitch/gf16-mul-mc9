// Validate the restriction-rank formula against an explicit binary polar
// matrix.
#include <algorithm>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
void require(bool b) {
  if (!b)
    abort();
}
int mul(int a, int b) {
  int p = 0;
  for (int j = 0; j < 4; j++)
    if ((b >> j) & 1)
      p ^= a << j;
  for (int j = 6; j >= 4; j--)
    if ((p >> j) & 1)
      p ^= 0b10011 << (j - 4);
  return p;
}
int trace(int a) {
  int b = mul(a, a), c = mul(b, b), d = mul(c, c);
  return a ^ b ^ c ^ d;
}
int det(int a, int b) { return mul(a & 15, b >> 4) ^ mul(a >> 4, b & 15); }
int trace_pairing(int a, int x) {
  return trace(mul(a & 15, x & 15) ^ mul(a >> 4, x >> 4));
}
int binary_rank(vector<int> v) {
  int r = 0;
  for (int j = 0; j < 8; j++) {
    int p = r;
    while (p < (int)v.size() && !(v[p] >> j & 1))
      p++;
    if (p == (int)v.size())
      continue;
    swap(v[r], v[p]);
    for (int k = r + 1; k < (int)v.size(); k++)
      if (v[k] >> j & 1)
        v[k] ^= v[r];
    r++;
  }
  return r;
}
// Enumerate row-reduced echelon bases by pivot positions and free entries.
void enumerate_spaces(int k, function<void(vector<int> const &)> visit) {
  vector<int> piv;
  function<void(int)> go = [&](int start) {
    if ((int)piv.size() == k) {
      vector<pair<int, int>> free;
      vector<int> normals(k);
      for (int i = 0; i < k; i++) {
        normals[i] = 1 << piv[i];
        for (int j = piv[i] + 1; j < 8; j++)
          if (find(piv.begin(), piv.end(), j) == piv.end())
            free.push_back({i, j});
      }
      int prev = 0;
      for (int mask = 0; mask < (1 << (int)free.size()); mask++) {
        int gray = mask ^ (mask >> 1);
        if (mask) {
          int j = __builtin_ctz(gray ^ prev);
          normals[free[j].first] ^= 1 << free[j].second;
        }
        prev = gray;
        visit(normals);
      }
      return;
    }
    for (int p = start; p < 8; p++) {
      piv.push_back(p);
      go(p + 1);
      piv.pop_back();
    }
  };
  go(0);
}
int main() {
  int inv[16] = {};
  for (int a = 0; a < 16; a++) {
    require(trace(a) == 0 || trace(a) == 1);
    if (a) {
      for (int b = 1; b < 16; b++)
        if (mul(a, b) == 1) {
          require(!inv[a]);
          inv[a] = b;
        }
      require(inv[a] != 0);
    }
  }
  int maxpart = 0;
  cout << "Trace intersection counts, lambda=0..15:";
  for (int z = 0; z < 16; z++) {
    int n = 0;
    for (int c = 1; c < 16; c++)
      n += trace(c) && trace(mul(z, inv[c]));
    maxpart = max(maxpart, n);
    cout << ' ' << n;
  }
  cout << "\n";
  require(maxpart == 6);
  // Coordinate pairings and polar forms for each pair of input vectors.
  static int dot[256][256], polar_form[16][256][256];
  for (int a = 0; a < 256; a++)
    for (int b = 0; b < 256; b++) {
      dot[a][b] = trace_pairing(a, b);
      int d = det(a, b);
      for (int c = 1; c < 16; c++)
        polar_form[c][a][b] = trace(mul(c, d));
    }
  for (int a = 1; a < 256; a++) {
    bool nonzero = false;
    for (int b = 0; b < 256; b++)
      nonzero |= dot[a][b];
    require(nonzero);
  }
  for (int k : {2, 3}) {
    long long count = 0, checks = 0;
    map<int, long long> hist;
    enumerate_spaces(k, [&](vector<int> const &normals) {
      count++;
      // Build a basis for the annihilator of the chosen normal space.
      vector<int> H, determinants;
      for (int x = 1; x < 256 && (int)H.size() < 8 - k; x++) {
        bool ok = true;
        for (int u : normals)
          ok &= !dot[u][x];
        if (ok) {
          auto v = H;
          v.push_back(x);
          if (binary_rank(v) > (int)H.size())
            H.push_back(x);
        }
      }
      require((int)H.size() == 8 - k);
      for (int i = 0; i < k; i++)
        for (int j = i + 1; j < k; j++)
          determinants.push_back(det(normals[i], normals[j]));
      int d = binary_rank(determinants), minimum_rank_count = 0;
      hist[d]++;
      for (int c = 1; c < 16; c++) {
        vector<int> rows(H.size());
        for (int i = 0; i < (int)H.size(); i++)
          for (int j = 0; j < (int)H.size(); j++)
            rows[i] |= polar_form[c][H[i]][H[j]] << j;
        int r = binary_rank(rows);
        bool is_isotropic = true;
        for (int z : determinants)
          is_isotropic &= !trace(mul(z, inv[c]));
        require(r == (is_isotropic ? 8 - 2 * k : (k == 2 ? 6 : 4)));
        minimum_rank_count += r == 8 - 2 * k;
        checks++;
      }
      require(minimum_rank_count == (1 << (4 - d)) - 1);
    });
    require(count == (k == 2 ? 10795 : 97155));
    cout << "codim=" << k << ", spaces=" << count
         << ", ranks compared=" << checks << ", determinant-span histogram:";
    for (auto [d, n] : hist)
      cout << ' ' << d << ':' << n;
    cout << "\n";
  }
  cout << "PASS\n";
}
