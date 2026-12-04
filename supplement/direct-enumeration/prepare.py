"""Generate the truth-table inputs for the direct fifth-gate enumeration."""
import argparse
from collections import Counter
from pathlib import Path
import sys

def raw(a, b):
    r = 0
    for i in range(4):
        if b >> i & 1:
            r ^= a << i
    for j in (6, 5, 4):
        if r >> j & 1:
            r ^= 19 << (j - 4)
    return r


M = [[raw(i, j) for j in range(16)] for i in range(16)]
D = (1, 16)


def shift_table(rows):
    image = {0: 0}
    for i in range(8):
        value = sum(((n >> i) & 1) << j for j, n in enumerate(rows + D))
        image.update({x ^ value: w ^ (1 << i) for x, w in image.items()})
    reps = {}
    for s in range(256):
        if s in reps:
            continue
        for im, w in image.items():
            reps[im ^ s] = (s, w)
    return reps


def trace(a):
    t = a
    for _ in range(3):
        a = M[a][a]
        t ^= a
    return t


LIN = [[trace(M[n % 16][z % 16] ^ M[n // 16][z // 16]) for z in range(256)] for n in range(256)]


def directions(rows):
    piv = {}
    for row in rows:
        val = row
        while val and val.bit_length() in piv:
            val ^= piv[val.bit_length()]
        if val:
            piv[val.bit_length()] = val
            yield row


def tables(case):
    ns = case[:6] + [1, 16]
    s = case[6]
    domain = [
        z
        for z in range(256)
        if all(
            ((LIN[a][z] | (LIN[b][z] << 1)) != (s >> (2 * i) & 3))
            for i, (a, b) in enumerate(zip(ns[::2], ns[1::2]))
        )
    ]
    xy = [M[z % 16][z // 16] for z in domain]

    def bits(v, j):
        return sum(((a >> j) & 1) << i for i, a in enumerate(v))

    aff = [(1 << len(domain)) - 1] + [bits(domain, j) for j in range(8)]
    goals = [bits(xy, j) for j in range(4)]
    return domain, aff, goals


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, help="emit only the first N three-direction domains")
    args = parser.parse_args()
    if args.limit is not None and args.limit <= 0:
        parser.error("--limit must be positive")
    source = Path(__file__).with_name("prefixes.txt")
    prefixes = [tuple(map(int, line.split())) for line in source.read_text().splitlines()]
    if len(prefixes) != 17424 or len(set(prefixes)) != 17424:
        raise ValueError("incomplete or duplicate prefix list")

    stats = Counter()
    number = 0
    for prefix in prefixes:
        for offset, (representative, _) in shift_table(prefix).items():
            if offset != representative:
                continue
            domain, affine, goals = tables(list(prefix) + [offset])
            if len(list(directions(affine))) != 9:
                raise ValueError("affine space does not have rank nine")
            target = list(directions(affine + goals))[9:]
            stats[len(target)] += 1
            if len(target) != 3:
                continue
            if len(domain) != 81:
                raise ValueError("unexpected domain size")
            parts = [part for word in affine + target for part in (word >> 64, word & ((1 << 64) - 1))]
            print(number, len(domain), *parts)
            number += 1
            if number == args.limit:
                return
    if stats != {3: 8960, 4: 10384}:
        raise ValueError(f"unexpected case counts: {stats}")
    print(f"Prepared {number} three-direction domains.", file=sys.stderr)


if __name__ == "__main__":
    main()
