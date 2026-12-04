# Reproducing the finite checks in Appendix A

These programs check quadratic normalization, restriction ranks and the one-layer lower bound for multiplication in the 16-element field. They also check the nine-AND construction on all 256 input pairs. The unrestricted lower bound has its own Lean proof and verification instructions in the main paper.

## Run the checks

Use Python 3.9 or later with assertions enabled and a C++17 compiler from GCC or Clang. The programs use the standard libraries and the compiler's integer bit-count operations. All inputs are generated locally. Run the following commands from the directory containing this README.

```sh
set -eu
mkdir -p build
python3 -I -B quadratic_normalization.py
c++ -std=c++17 -O2 base_checks.cpp -o build/base_checks
./build/base_checks
c++ -std=c++17 -O2 audit_supplement.cpp -o build/audit_supplement
./build/audit_supplement
```

Each program writes its counts to standard output and exits with status zero on success. The three checks can also be run separately.

## What to compare

| Program | Calculation | Expected result |
|---|---|---|
| `quadratic_normalization.py` | In dimensions 1 through 8, enumerate affine-equivalence representatives of the first quadratic factor. For each nontrivial representative, enumerate the kernel of the map that extracts terms of degree greater than two from the product. | 68 representatives, including 24 trivial families. Of 175,832 enumerated products, 81,852 have polar rank greater than two. Every such product belongs to the span of the constant and its two factors. |
| `base_checks.cpp` | Enumerate multisets of eight nonzero output columns, compare weight-four words with the trace incidence bound, classify the degenerate fourth pair, and evaluate the two-step tower construction. | 319,770 multisets, 15 meeting the minimum-distance condition. At least 14 weight-four words, with at most 6 incidences per gate. The ratio classes have sizes 6, 6 and 2. Of 97,155 three-spaces, exactly 255 pass the degenerate test and these are exactly the field-collinear spaces. The multiplier agrees on 256 of 256 inputs. |
| `audit_supplement.cpp` | Generate two- and three-dimensional normal spaces from their row-reduced echelon bases. For each space and each of 15 nonzero target forms, compare direct elimination on its restricted polar matrix with the determinant-span formula. | 161,925 ranks for 10,795 two-spaces and 1,457,325 ranks for 97,155 three-spaces, for 1,619,250 comparisons in total. The final line is `PASS`. |

Both C++ programs use the polynomial basis modulo `t^4 + t + 1`. The low bit is the constant coefficient. The rank checker independently computes the 16 trace incidence counts from the field operations. In order of the parameter from 0 through 15, the counts are

```text
0 4 4 4 4 4 6 6 5 3 5 3 5 3 3 5
```
