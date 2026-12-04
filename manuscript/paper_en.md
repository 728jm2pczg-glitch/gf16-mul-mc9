---
title: 'The Unrestricted Boolean Multiplicative Complexity of Multiplication in GF(16)'
subtitle: 'A Lean proof by affine restrictions and exact gate budgets'
date: 'Version 1.0.1 · 4 December 2026'
lang: en
---

**Nao Bando** · Independent Researcher · [nao.bando2026@gmail.com](mailto:nao.bando2026@gmail.com)

**Predominantly AI-generated work** · © 2026 Nao Bando · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

# Abstract

Multiplying two elements of $\mathbb F_{16}$ requires exactly nine AND gates in Boolean circuits with free affine operations. Both inputs to each AND may use the outputs of all preceding gates. A tower-field construction gives nine gates. For the lower bound, we show that a hypothetical eight-gate multiplier must satisfy 27 restrictions on its first four gates. The surviving 17,424 configurations give 19,344 cases after accounting for the gate constants and input translations. On 10,384 of these domains the outputs have four independent directions modulo affine functions. The four remaining gates then exhaust their dimension budget, and a certificate excludes a required output from the reachable function space. On the other 8,960 domains only three target directions remain. We fix an affine operand of the fifth gate on a smaller domain that retains three independent directions and excludes their realization with the three remaining gates. Lean 4.36.0 checks the unrestricted lower bound and the nine-gate construction. The distribution supplies both the proof sources and a standalone kernel export.

**Keywords.** Multiplicative complexity, finite field multiplication, Boolean circuits, affine restrictions, computer-assisted proof.

# 1. Introduction and scope

In XOR–AND complexity, the number of AND gates measures the nonlinear cost of a computation. A one-layer circuit forms products of affine functions of the original inputs. An unrestricted circuit may feed earlier products into later ones, and Boolean idempotence $z^2=z$ allows degree to decrease. The lower bound must therefore account for products whose factors contain earlier nonlinear values.

Mirwald and Schnorr [1] relate the multiplicative complexity of a scalar quadratic Boolean form to its polar rank. Find and Boyar [2] connect one-layer vector-valued circuits with linear codes. An online research register reports the unrestricted bracket $[8,9]$ for the four-output field product [3] and the one-layer value nine [4]. Morse [5] reports exact complexity nine for the seven-output unreduced product of two four-term binary polynomials. A circuit for that product followed by reduction modulo $t^4+t+1$ computes the four-output field product. Reduction is binary linear and costs no ANDs. Thus the field-product lower bound proved here also gives a lower bound of nine for the unreduced product. A lower bound on the latter alone does not imply the former.

**Theorem.** The unrestricted Boolean multiplicative complexity of the four-bit field product is nine.

We prove this statement for one fixed polynomial basis. A change of binary basis in either operand or in the output uses free linear operations, so the minimum also holds in any such basis.

# 2. Circuit model and target space

Write $F(x,y)=xy$. Put $K=\mathbb F_2[t]/(t^4+t+1)$ and write $z=(x,y)\in K^2\cong\mathbb F_2^8$. Every gate has the form

$$g_i=(\ell_i+P_i)(m_i+Q_i),$$

where $\ell_i,m_i$ are linear forms in $z$ and $P_i,Q_i$ are affine combinations of preceding AND outputs. The outputs are affine combinations of inputs and AND outputs. Constants, XOR, NOT and fan-out are free. All functions are evaluated in the Boolean algebra of functions, so multiplication is pointwise and $u^2=u$.

Let $\mathcal A$ be the affine-function space. The target space $\mathcal F$ modulo $\mathcal A$ consists of

$$q_c(x,y)=\operatorname{Tr}_{K/\mathbb F_2}(cxy),\qquad c\in K.$$

It has dimension four. Every nonzero element has polar rank eight. For a quadratic function $q$, write $B_q$ for the matrix of the alternating bilinear form $q(u+v)+q(u)+q(v)+q(0)$. On restriction to a codimension-$j$ affine space, the rank of a polar form decreases by at most $2j$. A product of affine functions has polar rank at most two. One AND enlarges the space spanned by the available wires modulo affine functions by at most one dimension.

For the prefix classification, encode an input normal as $n=(u,v)\in K^2$, representing the form $\operatorname{Tr}(ux+vy)$. The integers 0 through 15 encode polynomial coefficients in increasing degree. The integer encoding of $n$ is $u+16v$. The trace pairing is nondegenerate.

In the formal model, `GF16.Program.gate` appends one product. Its two operands are affine functions of the eight inputs and every earlier gate value. The four outputs of `GF16.Circuit n` are affine functions of the final wires. The specification `GF16.ComputesMultiplication` quantifies over all $16^2$ input pairs and all four output bits. It compares them with binary polynomial multiplication followed by cancellation of the terms of degrees 6, 5 and 4 modulo $t^4+t+1$.

The proof uses restrictions of **functions**. On a set $X$ of input points, let $\mathcal A_X$ be the space of restrictions of all affine Boolean functions and let $\mathcal T_X$ be the span of $\mathcal A_X$ and the four restricted output bits. We call $\dim(\mathcal T_X/\mathcal A_X)$ the number of target directions. It measures independence of truth tables on $X$, which can change when $X$ is made smaller.

# 3. A nine-gate construction and the one-layer bound

**Upper bound.** In the same polynomial basis, $u=6$ satisfies $u^2=u+1$, and $\theta=2$ satisfies $\theta^2=u+\theta$. Thus $K$ is a quadratic extension of $\mathbb F_4$. For two $\mathbb F_4$ elements $a_0+a_1u,b_0+b_1u$, compute $p=a_0b_0$, $q=a_1b_1$, $r=(a_0+a_1)(b_0+b_1)$. The product is $(p+q)+(r+p)u$. For elements $a+b\theta,c+d\theta$ of $K$, compute the three $\mathbb F_4$ products $P=ac$, $Q=bd$, $R=(a+b)(c+d)$ and return $(P+uQ)+(R+P)\theta$. All remaining operations are binary linear, so exactly nine ANDs suffice. The term `GF16.nine` lists those gates and the output masks. The theorem `GF16.nine_correct` checks all 256 inputs against the polynomial specification.

The displayed construction has one AND layer. A lower bound of nine in that model also follows from polar ranks and the weight distribution of a length-eight binary code (Appendix A.3). The next three sections establish the lower bound when later gates may use previous products.

# 4. Restrictions on the first three gates

In a hypothetical eight-gate circuit, set previous AND outputs to zero in each of the first three pairs of factors. The resulting six affine forms have ordinary input-linear parts. The proof first excludes the case in which these six parts are linearly dependent over $\mathbb F_2$.

For affine factors $s,t$, each of $s=0$, $t=0$ and $s+t=1$ forces $st=0$. A dependence allows one to choose at most two independent input conditions under which the first three gates are affine. After a translation and an invertible change of field coordinates the restriction has six free binary coordinates and belongs to one of four types. The original output bits still recover the four designated restricted targets up to affine corrections. These assertions about the actual gates, coordinates and outputs are proved together in `dependent_standard_prefix`.

Five AND gates remain. The first is a product of affine functions on the restriction. Its alternating form is zero or is determined by a binary plane of factor normals. There are 651 such planes in six dimensions. On each of the four domain types, the proof checks every possible form, including zero. A non-affine first product adds a direction outside the target space, since each nonzero target combination has polar rank at least four there. In either case the four subsequent gates must recover four independent directions relative to the available space.

The obstruction uses parity on translates of a two-dimensional space. Two functions each taking an even number of ones on four points cannot have a product taking exactly three ones there. If their product is a quadratic $q$ with odd parity on every translate of the selected plane, each translate therefore contains exactly one point where $q=1$. For a basis $d,e$ of that plane this implies $q=(\Delta_d q)(\Delta_e q)$ pointwise, where $\Delta_d q(z)=q(z+d)+q(z)$. Both derivatives are affine. The certificate chooses a plane on which every affine-product form allowed by the dimension budget has even parity, whereas a required target has odd parity. Starting with the available even functions gives a contradiction by induction on the remaining gates. The theorem `GF16.Codim2.dependent_impossible` applies the checked obstructions to the original circuit. Inserting an identically zero AND at the beginning puts any seven-gate multiplier into this dependent case. Repeated padding covers every smaller gate count.

# 5. Finite classification of the first four gates

For independent first-three pairs let $A,B,C$ be their binary normal planes. Select one nonzero normal from each. All $3^3=27$ choices are independent, so the three selected levels that make the first three products zero have a common solution. On the resulting five-dimensional affine space, the fourth gate is a product of affine functions. If $W$ is the target polar space there and $p$ the fourth polar form, the checked test retains a nonzero $p\in W$. In the other cases it tests whether the decomposable forms in $W+\langle p\rangle$ span that space. For the rejected cases the proof certifies a parity obstruction of the type in Section 4. A surviving test is a necessary condition on a multiplier.

The same restrictions exclude a degenerate fourth pair. Its span $D$ can therefore be represented by $(1,16)$, $(1,2)$, $(1,4)$ or $(1,6)$ in the integer coding of Section 2. Invertible field-linear input changes preserve the target space modulo affine functions. Expanding a transformed product gives a nonzero multiple of $xy$ plus terms proportional to $x^2$ and $y^2$, both binary-linear. Ordering the planes and choosing bases also transports the corresponding forbidden levels.

| Fourth-plane basis | Three-spaces retained by the test | Listed configurations of the first three planes |
|---|---:|---:|
| $(1,16)$ | 29,067 | 17,424 |
| $(1,2)$ | 18,975 | 0 |
| $(1,4)$ | 18,975 | 0 |
| $(1,6)$ | 13,215 | 0 |

The eight-dimensional input space has 10,795 binary planes and 97,155 binary three-spaces. The raw table covers every three-space. The theorem `GF16.Codim2.selected_numbers_flag` connects choices in an actual circuit to that table. For each fourth-plane type and each first plane $A$, checked changes of coordinates and Frobenius maps reduce the search to 573 representative keys in total. Two normals $b,c$ are adjacent when the triple $(a,b,c)$ passes for every nonzero $a$ in $A$. Requiring adjacency for all nine pairs $(b,c)$ from the nonzero normals of $B,C$ imposes all 27 tests. Exhaustion of the representative graphs, followed by checked transport back to the original coordinates, gives `GF16CompleteCover.covers`.

For each listed configuration, evaluate two basis normals from each of the four planes to form a linear map $J:\mathbb F_2^8\to\mathbb F_2^8$. The first four gates vanish precisely when the two bits in each block of $J(z)$ avoid one forbidden pair. At each gate this follows after the preceding gates have vanished. The four forbidden pairs admit $4^4=256$ tuples of offsets. Tuples differing by $J(h)$ give translated domains, and translation by $h=(a,b)$ changes the field product by the affine function $bx+ay+ab$. One representative per coset of $\operatorname{im}J$ suffices. The formal offset cover, `GF16AdmittedPrefixes.accepted`, accounts for all constants, including configurations for which these translations cannot realize every tuple of offsets. This gives 19,344 domain cases.

# 6. Excluding the four remaining gates

**Lemma (four remaining gates).** On every domain in the offset cover, four successive AND gates starting from the restricted affine functions cannot compute the required outputs.

We separate the domains according to the dimension of the restricted target space modulo affine functions. The theorem `GF16CompleteRows.every_row_hard` gives the exclusion on every row. The theorem `GF16RowRealization.row_fits` would give a four-gate realization on the corresponding row from any correct eight-gate circuit.

Suppose $r$ gates starting from a space $\mathcal A$ recover $r$ target directions independent modulo $\mathcal A$. Their final span contains the target-plus-affine space and can have dimension at most $\dim\mathcal A+r$. Equality forces every gate value into that target-plus-affine space. Thus every output must belong to the space reachable from $\mathcal A$ by XOR and by products whose results lie in the target-plus-affine space. Reachability here allows arbitrarily many such products. This is the principle formalized in `GF16Budget.exact_budget`.

*Four target directions (10,384 cases).* All four remaining gates are needed. Starting with $V_0=\mathcal A_X$, the reachable space is the stable value of the iteration

$$V_{i+1}=V_i+\operatorname{span}\{uv:u,v\in V_i,\ uv\in\mathcal T_X\}.$$

To bound this space, the certificate supplies a subspace $V$ containing $\mathcal A_X$ and missing at least one target. For every function in $\mathcal T_X$ outside $V$, it supplies a quartet on which that function has three ones and every member of $V$ has even parity. The four-point product observation from Section 4 therefore keeps all allowed products of members of $V$ inside $V$. The missing target is unreachable. The theorem `GF16Elimination.hard_entry` combines this obstruction with the four independent target directions.

*Three target directions (8,960 cases).* There is now room for the fifth AND to add a direction outside $\mathcal T_X$. Write it as $uv$ on $X$, with $u,v\in\mathcal A_X$. For each possible linear part of $u$, select a subset $Y\subseteq X$ where $u$ is constant. Both affine offsets of that linear part are constant there. The value of $uv$ on $Y$ is either zero or $v$, so it adds no direction modulo $\mathcal A_Y$. The certificate verifies that three restricted targets remain independent modulo $\mathcal A_Y$ and that a required target is unreachable under the same product rule. The three remaining AND gates would have to recover all three directions, contradicting the exact-budget principle. The choice of $Y$ may depend on $u$.

Checked maps transfer this exclusion from 118 representative domains to all 8,960 cases. Each representative has entries for 255 nonzero normals and one constant case, making 30,208 entries. An entry for a nonzero normal specifies which of its two level sets to use. The slice table uses a coordinate mask `selector`. For input code $z=x+16y$, the selected linear form is the parity of the bits common to $z$ and that mask. For example, the prefix normal numbered 1 represents $\operatorname{Tr}(x)$, which is bit 3 of $x$ when the lowest bit is numbered 0. The same form therefore has selector 8. The theorem `GF16Budget.remove_first` isolates gate five. The theorems `GF16Slice.slice_cut` and `GF16Slice.exclude_ledger` exclude its continuation, and `GF16OrbitCut.transport` transfers the exclusion. Together the branches give `GF16CompleteRows.every_row_hard`. The prefix cover, offset cover and this exclusion are the three inputs to the lower bound in `ExactMinimum.lean`. Together with the construction of Section 3, this proves the theorem.

# 7. Reproducing the verification

The final theorem is `GF16.exact_nine` in `ExactMinimum.lean`. Read its statement alongside the definitions in `Circuit.lean`. The complete bundle, `GF16-AND9-v1.0.1-archive.zip`, includes the exported proof. The smaller source distribution omits the export. Download the complete bundle from the release page below.

[https://github.com/728jm2pczg-glitch/gf16-mul-mc9/releases/tag/v1.0.1](https://github.com/728jm2pczg-glitch/gf16-mul-mc9/releases/tag/v1.0.1)

Both checks run offline after toolchain setup. Start in the extracted distribution directory with Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`). Set `LEAN_BIN` to the actual directory containing both executables.

~~~sh
LEAN_BIN=/path/to/lean-4.36.0/bin
export PATH="$LEAN_BIN:$PATH"
"$LEAN_BIN/lean" --version
~~~

**Rebuild from source.** With Python 3.9 or later, choose a fresh build directory.

~~~sh
python3 -I -B verification/verify-exact.py \
  "$LEAN_BIN/lean" verification/exact-nine-sources.zip \
  local-build --jobs 2
~~~

The verifier checks source hashes, builds in dependency order and runs `leanchecker` on each module. A successful run prints `Verified all 5035 modules, including ExactMinimum` and records the results in `local-build/verification.json`. To continue an interrupted run, append `--resume` to the same command.

**Check the exported proof.** The following command replays the declarations for `GF16.exact_nine` in a fresh kernel environment.

~~~sh
"$LEAN_BIN/leanchecker" --from-export \
  verification/exact-nine.ndjson
~~~

An earlier standalone replay of this export returned exit code 0 and `Lean default kernel accepts the solution`.

By version 1.0, all 5,035 modules had cumulatively passed compilation and individual kernel replay. During preparation of version 1.0, we checked the existing results for 5,034 dependencies and recompiled and replayed the final module, `ExactMinimum`. For version 1.0.1 we compared SHA-256 digests and confirmed that the proof source archive and export were identical to those in version 1.0. The final theorem depends on the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`.

The SHA-256 digests, in the order `exact-nine-sources.zip`, `exact-nine.ndjson`, are

~~~text
db97b05d5112f60829285e0204829f2565b186ba87f248e7aa8558f15c922000
8a8b69fba132e79d19390fa3d17dc3e3715a5272b575a5115639e632fedbafd2
~~~

# 8. Numerical checks and scope

The following numerical checks concern the four-output map and the circuit model of Section 2. The lower-bound proof uses the certificates in Sections 4–6.

Two implementations computed the following closure dimensions on the original zero domains $X$. All dimensions are measured modulo $\mathcal A_X$.

| Target directions on $X$ | Directions reached by closure on $X$ | Cases |
|---:|---:|---:|
| 3 | 0 | 8,960 |
| 4 | 0 | 3,436 |
| 4 | 1 | 5,836 |
| 4 | 2 | 1,112 |
| | Total | 19,344 |

These counts describe unrestricted iteration with products constrained to $\mathcal T_X$. On the 8,960 three-direction domains, a four-gate realization could use one intermediate outside that space. The half-domain argument in Section 6 supplies the missing exclusion.

A direct C++ enumeration checked 10,035 nonzero classes of fifth-gate products on each of the 8,960 three-direction domains, totalling 89,913,600 cases. A separate implementation recomputed the class counts on 118 representatives. It recovered the aggregate counts by weighting the representatives with the numbers of domains assigned to them in the formal proof data. This second computation uses the representative assignments and their multiplicities from those data.

The separate implementation also examined all 4,587,520 choices of mask and side on the 8,960 domains (256 masks and two sides per domain). Each possible linear part admitted a suitable restriction. Of the 30,208 entries used on representative domains, 97 select side 1. For 36 of these, the side-0 closure reached all three targets. For the other 61, quartets on side 0 did not certify the closure itself. Every chosen side passed both checks.

**Contributions, AI use and review.** Nao Bando proposed several ideas about shortening computations and refined the questions under investigation through dialogue with an AI system. For example, Bando asked whether reusing an intermediate result could hinder a later computation. The AI system formulated this question in terms of unwanted cross terms that arise when two products are computed together. Bando requested a separate paper on the field multiplication result and machine verification of its proof.

AI systems developed the mathematical argument, implemented the Lean proof and the separate numerical checks, and drafted the manuscript. The Lean kernel checked the proof as described in Section 7. The manuscript has not undergone external human peer review.

# Appendix A. Quadratic products, restriction ranks and one-layer circuits

The finite checks in this appendix use the Python and C++ programs in `supplement/appendix/`. The main proof in Sections 4–6 tracks unrestricted intermediate gates directly.

## A.1. Finite normalization of quadratic products

**Lemma A.1.** For at most eight variables, if $a,b$ and $ab$ all have Boolean algebraic degree at most two, then either $\operatorname{rank}B_{ab}\le 2$ or $ab\in\operatorname{span}\{1,a,b\}$.

**Finite proof.** Up to invertible affine change of variables, the first factor has the form

$$a=\sum_{i=1}^{r}z_{2i-1}z_{2i}+\epsilon z_{2r+1}+\delta,$$

with the radical term omitted when $2r=n$, and the constant absorbed by a translation when $\epsilon=1$. This follows by symplectic reduction of the polar form and elimination of linear terms on the nondegenerate blocks. For the affine case, if $a$ is a nonconstant affine coordinate, a quadratic product vanishing at $a=0$ is $a$ times an affine function. For each remaining canonical first factor, take the space of all second factors of degree at most two. Multiplication by $a$ followed by extraction of monomials of degree at least three is a linear map on that space. Enumerate its entire kernel. For each second factor, compute the product and its polar rank. The verifier `quadratic_normalization.py` checks the stronger alternative $ab\in\{a,b,1+a+b\}$ whenever the rank exceeds two. It records 68 canonical factors, including 24 trivial families, 175,832 enumerated admissible products and 81,852 high-rank dependent products, with no exception for $1\le n\le8$.

**Corollary.** Any circuit on at most eight variables whose intermediate functions all have degree at most two can be normalized to one AND layer without increasing its AND count. A rank-two new direction is an affine term plus a product of affine functions (symplectic normal form). A higher-rank product in the span of its inputs and 1 introduces no new direction. Induct on the gate order. The hypothesis requires every intermediate function in the circuit to be quadratic or affine.

## A.2. Ranks after restriction

Let $H$ be the annihilator of a binary normal space $N$ of dimension $j\le3$, and let $\Delta$ be the binary span of $\det(n_i,n_k)$ over pairs of basis normals. For $c\ne0$, the polar form of $q_c$ is nondegenerate. Its orthogonal complement of $H$ has dimension $j$. The pairing of its basis vectors is $\operatorname{Tr}(\det(n_i,n_k)/c)$. Hence, for $j=2,3$, the restricted rank is $8-2j$ exactly when $1/c$ is trace-orthogonal to $\Delta$, and otherwise it is $8-2j+2$. Writing $e=\dim\Delta$, the number of nonzero $c$ at the smaller rank is $2^{4-e}-1$.

For $j=3$, if $N$ is not contained in a field line, take two field-independent normals $n_1,n_2$ and write $n_3=an_1+bn_2$. The determinant span contains $D,aD,bD$, where $D\ne0$. Its dimension is at least two, since dimension one would make $n_3$ binary-dependent. Thus at most three target forms have rank two, and those cannot span the four-dimensional target. If $N$ is contained in a field line, every nonzero restricted target has rank two. The independent rank checker `audit_supplement.cpp` confirms the formula for all 10,795 binary two-spaces and 97,155 three-spaces (1,619,250 target-rank comparisons).

## A.3. The lower bound for one AND layer

**Lemma A.3.** No one-layer circuit of at most eight AND gates computes $F$.

Pad a candidate to eight gates. The rows of the output coefficient matrix span a binary $[8,4]$ code in which each nonzero codeword has weight $w_c\ge4$, because $q_c$ has polar rank eight. A zero column would give total weight at most 56, less than 60, so all columns are nonzero. Summing weights over the 15 nonzero codewords gives 64. Let $d_c=w_c-4$ and let $e$ count unordered pairs of equal columns. Counting ordered pairs of active positions gives $\sum_c w_c^2=288+8e$, since a pair of unequal nonzero columns is simultaneously active for four codewords and an equal pair for eight. Therefore

$$\sum_c d_c=4,\qquad \sum_c d_c^2=16+8e\le(\sum_c d_c)^2=16.$$

Equality forces fourteen weight-four words and one weight-eight word. The required number of gate incidences in weight-four words is 56.

Let $P=uv^\top+vu^\top$ be a rank-two summand participating in a weight-four word $q_c$. Removing it leaves rank at most six, hence $u^\top B_{q_c}^{-1}v=1$. This follows directly from the kernel equation of the rank-two update. In trace coordinates, the condition is $\operatorname{Tr}(z/c)=1$, where $z=\det(u,v)\in K$. Participation is also specified by $\operatorname{Tr}(wc)=1$ for a nonzero output coefficient $w\in K$. Substitute $t=wc$ and $\lambda=wz$. There are only sixteen cases for $\lambda$. The counts for $\lambda=0,\ldots,15$ in the chosen polynomial basis are

$$0,4,4,4,4,4,6,6,5,3,5,3,5,3,3,5.$$

Thus a gate can occur in at most six weight-four words, for at most $8\cdot6=48$ incidences. This contradicts 56. Both `base_checks.cpp` and `audit_supplement.cpp` check these finite arithmetic conditions. The former also enumerates all 319,770 column multisets.

# References

[1] R. Mirwald and C. P. Schnorr, “The multiplicative complexity of quadratic boolean forms,” *Theoretical Computer Science* 102(2), 307–328, 1992. DOI: [10.1016/0304-3975(92)90235-8](https://doi.org/10.1016/0304-3975(92)90235-8).

[2] M. G. Find and J. Boyar, “Multiplicative Complexity of Vector Valued Boolean Functions,” arXiv:1407.6169. [arXiv record](https://arxiv.org/abs/1407.6169). Background on one-layer circuits and codes.

[3] Slop Dealer Research, “Multiplicative complexity bracket for GF(2^4) multiplication,” entry ML-076, 4 September 2026. [Online register](https://slopdealer.com/research/papers/ml-076/). Status report, not an independent peer-reviewed certification.

[4] Slop Dealer Research, “Exact quadratic multiplicative complexity of GF(2^4) multiplication and polymul_4,” entry MF-167, 4 September 2026. [Online register](https://slopdealer.com/research/papers/mf-167/).

[5] G. Morse, “Unrestricted Boolean Multiplicative Complexity of Four-Term Binary Polynomial Multiplication: Rational Places, Hasse Jets, and the Failure of Nonlinear Feedback,” arXiv:2608.30238, 31 August 2026. [arXiv record](https://arxiv.org/abs/2608.30238). The reported theorem concerns a different output map.
