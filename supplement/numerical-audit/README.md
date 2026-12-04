# Numerical checks for multiplication in GF(16)

This supplement recomputes the finite tables used in the manuscript. The C++ programs construct domains and evaluate products with 256-bit truth tables. The Python programs compare the resulting rows, exceptional half-domains and side choices with the tables distributed in the Lean sources. Formal verification of the theorem has its own entry point in the top-level README.

## Running the checks

Use Python 3.10 or later and a C++17 compiler supporting the GCC/Clang bit-count builtins. The command uses the Python standard library and the system C++ compiler. Run it from this directory with a path to a new work directory. Its parent directory must exist.

```sh
python3 -I -B run.py ../../numerical-run --jobs 4
```

The default proof input is `../../verification/exact-nine-sources.zip`, relative to this file. Use `--sources PATH` to specify another copy and `--cxx clang++` to select a compiler. The driver verifies input hashes before compiling. It records intermediate tables and per-representative counts in the work directory. On success it prints `Numerical checks passed.` followed by the location of `summary.json`. A failed comparison exits with a nonzero status. Each run requires a fresh directory.

## Inputs and tests

- **Prefixes.** Each of the 17,424 lines of `inputs/prefixes.txt` gives six field-dual normals in three pairs. The fourth pair is fixed to (1,16). The normal with byte value u+16v acts on (x,y) by the absolute trace of ux+vy. The field modulus is t⁴+t+1. A row consists of such a prefix and the least offset in its translation class. The C++ program constructs the rows from the supplied prefix list. Exhaustiveness of the reduction to these prefixes is part of the formal proof.
- **Rows.** The program constructs 19,344 distinct rows. Of these, 10,384 have four independent target directions modulo the affine functions and 8,960 have three. The Python reader checks the full row set, each row's proof route and the 118 representative identifiers in the Lean sources.
- **Half-domains.** For each of the 8,960 three-direction rows the program considers all 256 coordinate linear functionals and both sides of the cut. Of the 4,587,520 row/selector/side triples, 4,578,560 have nonempty domains. A half is usable when all three target directions remain independent and the relative closure misses at least one. Exactly 1,392 nonempty halves are unusable. A further 5,352 usable halves have no quartet certificate for the relative closure itself. Each admits a certificate for a larger proper subspace. The driver compares the complete recomputed exception sets, including shared fields, with `inputs/unusable.txt` and `inputs/missing-certificate.txt`. Each line identifies the six normals, the offset, the selector and the relevant side.
- **Product classes.** For each of 118 representatives the program constructs all 10,035 nonzero classes of affine products modulo the affine functions on that domain. The driver weights each representative's histogram by its number of rows in the Lean routing table. The resulting 89,913,600 classes counted with multiplicity split into 89,820,800 with no additional closure direction and 92,800 with one. The direct computation covers the representatives. The extension to the 8,960 rows uses the symmetries identified in the proof.
- **Side choices.** For all 30,208 representative/form entries the Python checker reconstructs the cuts and tests both the serving and certificate conditions. The 97 entries using side one coincide with the computed exceptions for side zero at the chosen selectors. In 36 cases side zero is unusable. In 61 it is usable but lacks a certificate for the relative closure. See `switches.txt` for individual entries, `compare-slices.txt` for the comparison and `entries.txt` for all cuts.

The Python comparison reads the Lean sources as text. The numerical computations and comparisons run locally.
