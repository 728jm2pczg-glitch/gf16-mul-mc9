"""Finite verification of quadratic-only normalization for n <= 8.
For every affine-equivalence representative a, solve the linear equations
on b of degree <= 2 ensuring ab has degree <= 2. Enumerate the entire
kernel and check that ab either has polar rank <= 2 or is in span(1,a,b).
No external packages. Truth tables and Boolean ANF are represented by ints.
"""

from itertools import combinations


def xor_span(basis):
    v = [0]
    for b in basis:
        v += [x ^ b for x in v]
    return v


def rk(values):
    piv = {}
    for a in values:
        while a:
            i = a.bit_length()
            if i not in piv:
                piv[i] = a
                break
            a ^= piv[i]
    return len(piv)


def kernel(columns):
    """Return basis of coefficient vectors mapped to zero."""
    piv = {}
    null = []
    for i, a in enumerate(columns):
        b = 1 << i
        while a:
            j = a.bit_length()
            if j not in piv:
                piv[j] = (a, b)
                break
            x, y = piv[j]
            a ^= x
            b ^= y
        if not a:
            null.append(b)
    assert len(null) + len(piv) == len(columns)
    return null


def apply(c, columns):
    z = 0
    while c:
        bit = c & -c
        z ^= columns[bit.bit_length() - 1]
        c ^= bit
    return z


def check(n):
    N = 1 << n
    full = (1 << N) - 1
    masks = [sum(1 << x for x in range(N) if (x >> i) & 1) for i in range(n)]

    def mobius(t):
        for i, mask in enumerate(masks):
            t ^= (t << (1 << i)) & mask
        return t

    pairs = list(combinations(range(n), 2))
    monos = [0] + [1 << i for i in range(n)] + [(1 << i) | (1 << j) for i, j in pairs]
    low = sum(1 << m for m in monos)
    truth = [mobius(1 << m) for m in monos]

    def polar_rank(poly):
        rows = [0] * n
        for i, j in pairs:
            if poly >> ((1 << i) | (1 << j)) & 1:
                rows[i] ^= 1 << j
                rows[j] ^= 1 << i
        return rk(rows)

    representatives = pairs_checked = high = linear_trivial = 0
    for r in range(n // 2 + 1):
        base = sum(1 << ((1 << (2 * i)) | (1 << (2 * i + 1))) for i in range(r))
        # Radical linear part either 0 or one coordinate; constant can be
        # absorbed by translation when that radical part is nonzero.
        for radical in range(1 + (2 * r < n)):
            for const in range(1 if radical else 2):
                a_anf = base ^ ((1 << (1 << (2 * r))) if radical else 0) ^ const
                a = mobius(a_anf)
                representatives += 1
                assert polar_rank(a_anf) == 2 * r
                if a == 0 or a == full:
                    # ab is identically zero or b, for all b, without enumeration.
                    linear_trivial += 1
                    continue
                if r == 0:
                    # a is nonconstant affine. Set a as coordinate x0.
                    # ab of degree <=2 and zero on x0=0 has form x0*affine.
                    linear_trivial += 1
                    continue
                high_cols = [mobius(a & t) & ~low for t in truth]
                ker = kernel(high_cols)
                assert all(apply(c, high_cols) == 0 for c in ker)
                b_basis = [apply(c, truth) for c in ker]
                for b in xor_span(b_basis):
                    pairs_checked += 1
                    q = a & b
                    q_anf = mobius(q)
                    assert q_anf & ~low == 0
                    if polar_rank(q_anf) > 2:
                        high += 1
                        assert q in (a, b, a ^ b ^ full), (
                            n,
                            r,
                            radical,
                            const,
                            a,
                            b,
                            q,
                        )
    print(
        f"n={n}: canonical first factors={representatives}, trivial families={linear_trivial}, enumerated admissible second factors={pairs_checked}, high-rank dependent products={high}"
    )
    return representatives, linear_trivial, pairs_checked, high


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled (omit -O and -OO).")
    totals = [0] * 4
    for n in range(1, 9):
        for i, v in enumerate(check(n)):
            totals[i] += v
    print(
        "TOTAL representatives, trivial families, enumerated products, high-rank dependent products:",
        *totals,
    )
    print("PASS: quadratic-only normalization for every input dimension 1..8")
