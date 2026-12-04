#!/usr/bin/env python3
"""Add up the per-process logs of cert_full and write the two lists of half-domains.

usage: python3 -I -B summarize_cert_full.py <unusable_out> <missing_out> <log> [<log> ...]

<unusable_out>  every nonempty half that is NOT usable (the relative closure reaches all three target
                directions, or the directions are no longer independent)
<missing_out>   every usable half that has NO certificate of the Lean format with W = relative closure

Line format of both lists (fields separated by " ; "):
  L0 L1 L2 L3 L4 L5 ; offset=S ; selector=K ; side=C ; points=P ; ... ; other_side=...
The half is X' = X with L_K = C, where X is the domain of the row (L0..L5; S) and L_K(z) = parity(K & z).
other_side describes the half (K, 1 - C) of the same row:
  usable_with_closure_certificate | usable_without_closure_certificate | unusable | empty
"""
import collections
import re
import sys

ROWKEY = r"(\d+) (\d+) (\d+) (\d+) (\d+) (\d+) s=(\d+) sel=(\d+) side=(\d+)"
UNUSABLE = re.compile(r"UNUSABLE " + ROWKEY + r" points=(\d+) domain=(\d+) dimA=(\d+) rt=(\d+) rc=(\d+)$")
NC0 = re.compile(r"NC0 " + ROWKEY + r" points=(\d+) dimA=(\d+) rc=(\d+) flats=(\d+) uncovered=(\d+) bigger=(\d+)$")


def main():
    out_unusable, out_missing = sys.argv[1], sys.argv[2]
    tot = collections.Counter()
    hist = collections.Counter()
    unusable = {}
    missing = {}
    row_lines = []
    unparsed = 0
    for name in sys.argv[3:]:
        for line in open(name, encoding="utf-8"):
            line = line.rstrip("\n")
            if line.startswith("SUM "):
                for k, v in re.findall(r"(\w+)=(-?\d+)", line):
                    tot[k] += int(v)
            elif line.startswith("HIST "):
                m = re.match(r"HIST points=(\d+) dimA=(\d+) rc=(\d+) flats=(\d+) usable=(\d+) cert0=(\d+) certAny=(\d+) none=(\d+)$", line)
                key = tuple(int(m[i]) for i in range(1, 5))
                for j, name2 in enumerate(("usable", "cert0", "certAny", "none")):
                    hist[key + (name2,)] += int(m[5 + j])
            elif line.startswith("UNUSABLE "):
                m = UNUSABLE.match(line)
                v = [int(x) for x in m.groups()]
                key = (tuple(v[:6]), v[6], v[7], v[8])
                assert key not in unusable
                unusable[key] = dict(points=v[9], domain=v[10], dimA=v[11], rt=v[12], rc=v[13])
            elif line.startswith("NC0 "):
                m = NC0.match(line)
                v = [int(x) for x in m.groups()]
                key = (tuple(v[:6]), v[6], v[7], v[8])
                assert key not in missing
                missing[key] = dict(points=v[9], dimA=v[10], rc=v[11], flats=v[12], uncovered=v[13], bigger=v[14])
            elif line.startswith("ROW "):
                row_lines.append(line)
            elif line.strip():
                unparsed += 1
    assert not (set(unusable) & set(missing))

    def other_side(key):
        row, s, sel, side = key
        if sel == 0:
            return "empty"
        o = (row, s, sel, 1 - side)
        if o in unusable:
            return "unusable"
        if o in missing:
            return "usable_without_closure_certificate"
        return "usable_with_closure_certificate"

    with open(out_unusable, "w", encoding="utf-8") as f:
        for key in sorted(unusable):
            d = unusable[key]
            assert 0 < d["points"] < d["domain"]
            f.write("%s ; offset=%d ; selector=%d ; side=%d ; points=%d ; rank_of_targets=%d ; closure_dim=%d ; other_side_points=%d ; other_side=%s\n"
                    % (" ".join(str(x) for x in key[0]), key[1], key[2], key[3], d["points"], d["rt"], d["rc"], d["domain"] - d["points"],
                       other_side(key)))
    wdim = {2: 1, 4: 2}
    with open(out_missing, "w", encoding="utf-8") as f:
        for key in sorted(missing):
            d = missing[key]
            f.write("%s ; offset=%d ; selector=%d ; side=%d ; points=%d ; closure_dim=%d ; flats=%d ; uncovered=%d ; smallest_working_W_dim=%s ; other_side=%s\n"
                    % (" ".join(str(x) for x in key[0]), key[1], key[2], key[3], d["points"], d["rc"], d["flats"], d["uncovered"],
                       wdim.get(d["bigger"], "none"), other_side(key)))

    print("rows with three target directions:", tot["rows3"])
    print("nonempty halves:", tot["halves"], "; usable:", tot["usable"], "; not usable:", tot["halves"] - tot["usable"],
          "; UNUSABLE lines:", len(unusable))
    print("usable halves with a certificate for W = relative closure:", tot["cert0"])
    print("usable halves with a certificate for some W:", tot["certAny"], "; only for a larger W:", tot["certBigOnly"],
          "; for no W at all:", tot["certNone"], "; NC0 lines:", len(missing))
    print()
    print("(row, linear form n) pairs, n = 0..255:", tot["pairs"])
    print("  n constant on some usable half:", tot["pairs_math"])
    print("  n constant on some usable half that has a W = closure certificate:", tot["pairs_cert0"])
    print("  n constant on some usable half that has a certificate for some W:", tot["pairs_cert"])
    print("rows in which all 256 forms are served: by a usable half", tot["rows_math"], "; with a W = closure certificate", tot["rows_cert0"],
          "; with some certificate", tot["rows_cert"], "; ROW lines (a form without a certificate):", len(row_lines))
    print()
    print("usable halves by (points, dim of the affine functions, closure dim, number of 2-flats inside the half):")
    keys = sorted(set(k[:4] for k in hist))
    for k in keys:
        print("  points=%d dimA=%d rc=%d flats=%d : usable=%d with_closure_certificate=%d with_some_certificate=%d none=%d"
              % (k + (hist[k + ("usable",)], hist[k + ("cert0",)], hist[k + ("certAny",)], hist[k + ("none",)])))
    print()
    print("list of halves that are not usable:", len(unusable))
    c = collections.Counter((d["points"], d["rt"], d["rc"]) for d in unusable.values())
    for (p, rt, rc), n in sorted(c.items()):
        print("  points=%d rank_of_targets=%d closure_dim=%d : %d" % (p, rt, rc, n))
    c = collections.Counter(key[3] for key in unusable)
    print("  by side:", dict(sorted(c.items())))
    c = collections.Counter(other_side(key) for key in unusable)
    print("  the other side of the same cut:", dict(sorted(c.items())))
    c = collections.Counter((d["domain"] - d["points"]) for d in unusable.values())
    print("  points on the other side:", dict(sorted(c.items())))
    perrow = collections.Counter((key[0], key[1]) for key in unusable)
    print("  rows touched:", len(perrow), "; rows by number of such halves:", dict(sorted(collections.Counter(perrow.values()).items())))
    print()
    print("list of usable halves without a certificate for W = relative closure:", len(missing))
    c = collections.Counter((key[3], d["points"], d["dimA"], d["rc"], d["flats"], d["uncovered"], d["bigger"]) for key, d in missing.items())
    for k, n in sorted(c.items()):
        print("  side=%d points=%d dimA=%d closure_dim=%d flats=%d uncovered=%d elements_of_smallest_working_U=%d : %d" % (k + (n,)))
    c = collections.Counter(other_side(key) for key in missing)
    print("  the other side of the same cut:", dict(sorted(c.items())))
    perrow = collections.Counter((key[0], key[1]) for key in missing)
    print("  rows touched:", len(perrow), "; rows by number of such halves:", dict(sorted(collections.Counter(perrow.values()).items())))
    print()
    cuts = collections.Counter()
    for key in list(unusable) + list(missing):
        cuts[(key[0], key[1], key[2])] += 1
    c = collections.Counter(cuts.values())
    print("cuts (row, selector) by the number of sides in either list:", dict(sorted(c.items())))
    print("  cuts with exactly one such side:", c.get(1, 0), "; with both sides:", c.get(2, 0))
    print()
    print("cross-check on every verify_stride-th usable half:")
    print("  plain-loop recomputation of the W = closure answer: halves", tot["vchecked"], "; mismatches", tot["vmismatch"])
    print("  proper subspaces NOT containing the closure directions: tested", tot["vforeign"], "; passing", tot["vforeign_pass"])
    print("lines not understood:", unparsed)


if __name__ == "__main__":
    main()
