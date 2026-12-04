# Multiplication in GF(16) requires exactly nine AND gates

**Nao Bando (坂東 尚) · Independent Researcher · Version 1.0.1**

Email for correspondence · [nao.bando2026@gmail.com](mailto:nao.bando2026@gmail.com)

The paper proves an exact bound for the four output bits of multiplication modulo (t^4+t+1). In this circuit model, XOR, constants and fan-out are free. Both inputs of every two-input AND may use every earlier gate output. The proof excludes all circuits with eight or fewer AND gates and supplies a nine-gate circuit.

[English paper](paper_en.pdf) · [日本語論文](paper_ja.pdf) · [English manuscript](manuscript/paper_en.md) · [日本語原稿](manuscript/paper_ja.md).

## Inspect the theorem

The formal statement is `GF16.exact_nine` in `ExactMinimum.lean`. Read `Circuit.lean` for the semantics of the input bits, multiplication, gate evaluation and four output bits. The files are in `verification/exact-nine-sources.zip`. The archive also contains the certificate data as Lean source.

## Verify the formal proof

Use the official [Lean 4.36.0 release](https://github.com/leanprover/lean4/releases/tag/v4.36.0), commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Both `lean` and `leanchecker` must come from that release. Run the following from the directory containing this README. The proof uses the Lean standard library and no separately installed Lean packages. Once the toolchain is installed, both routes work offline.

```sh
LEAN_BIN=/path/to/lean-4.36.0/bin
"$LEAN_BIN/lean" --version
shasum -a 256 -c SHA256SUMS
```

On Linux, the manifest can be checked with `sha256sum -c SHA256SUMS`.

**Source build.** With Python 3.9 or later, give the verifier a new build directory. Allow space for the unpacked sources, logs and about 5.1 GiB of compiled modules. Keep the source archive compressed when passing it to the verifier.

```sh
python3 -I -B verification/verify-exact.py \
  "$LEAN_BIN/lean" verification/exact-nine-sources.zip local-build --jobs 2
```

A successful run prints `Verified all 5035 modules, including ExactMinimum` and writes `local-build/verification.json`. Each module must pass compilation and individual kernel replay. Inspect `local-build/source/ExactMinimum.lean`, its imports and `local-build/logs/ExactMinimum.compile.log` for the final statement and reported axioms. After an interruption, rerun the same command with `--resume` using your own build directory.

**Standalone kernel check.** In the complete artifact bundle, the exported theorem and its dependencies are in `verification/exact-nine.ndjson` (409,793,390 bytes). The smaller source distribution omits this file. Download the complete bundle from the [version 1.0.1 release](https://github.com/728jm2pczg-glitch/gf16-mul-mc9/releases/tag/v1.0.1) for this route. The recorded check on Apple Silicon took about 179 minutes.

```sh
"$LEAN_BIN/leanchecker" --from-export verification/exact-nine.ndjson
```

The expected exit status is zero with `Lean default kernel accepts the solution`. This check replays the supplied declarations. Match the export digest below and inspect the theorem and its circuit specification when assessing the mathematical claim. The last declaration in this export is `GF16.exact_nine`. Its only axioms are `propext`, `Classical.choice` and `Quot.sound`.

| Artifact | SHA-256 |
|---|---|
| `verification/exact-nine-sources.zip` | `db97b05d5112f60829285e0204829f2565b186ba87f248e7aa8558f15c922000` |
| `verification/exact-nine.ndjson` | `8a8b69fba132e79d19390fa3d17dc3e3715a5272b575a5115639e632fedbafd2` |

## Reproduce the supplementary computations

The [direct C++ enumeration](supplement/direct-enumeration/README.md) covers the 89,913,600 fifth-gate classes on all 8,960 domains. The [numerical audit](supplement/numerical-audit/README.md) checks the half-domains, representative counts and the 97 entries that select side 1 (English Section 8, “Numerical checks and scope”, and Japanese Section 7.3). Its 118 representative calculations use the multiplicities in the proof data to recover the aggregate counts. The [finite checks for Appendix A](supplement/appendix/README.md) cover quadratic normalization, ranks under restriction and the one-layer calculation. Their individual READMEs give the inputs, commands and expected output. The main theorem can be verified independently of these supplementary checks.

## Manuscript and attribution

The editable sources are Markdown with TeX math. [Typesetting instructions](manuscript/README.md) describe how to render or print them. Both PDFs include the AI-contribution disclosure and describe the scope of the numerical checks. [Third-party notices](licenses/THIRD-PARTY-NOTICES.md) identify the upstream components.

## Reuse and improvements

The paper, documentation and original supplementary data use CC BY 4.0. The original Lean proof, verification and supplementary code, and typesetting code use Apache-2.0. See the [license terms by file type](LICENSE.md) and [third-party notices](licenses/THIRD-PARTY-NOTICES.md).

Corrections and improvements are welcome. Report a problem through [GitHub Issues](https://github.com/728jm2pczg-glitch/gf16-mul-mc9/issues), propose an edit through a [pull request](https://github.com/728jm2pczg-glitch/gf16-mul-mc9/pulls), or email [Nao Bando](mailto:nao.bando2026@gmail.com). Sharing improvements is voluntary.
