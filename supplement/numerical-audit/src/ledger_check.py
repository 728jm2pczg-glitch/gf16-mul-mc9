#!/usr/bin/env python3
"""Compare the slice data of the final Lean sources (118 representatives x 256 entries) with the numerical results.

The Lean files are parsed as text. For every entry (n, slice) of every representative:
  own checks   : the domain is rebuilt from the multiplication definition; the cut is X' = X with L_selector = side;
                 the linear form L_n is constant on X'; the three chosen goals are independent modulo the affine
                 functions on X'; the half is looked up in the numerical two lists (unusable halves; usable halves without a
                 certificate for W = closure).
  re-evaluation: a transliteration of the Lean Boolean `Good row entry` (verified && serves) is evaluated on the
                 entry's own data (the Lean function `pivots` is replaced by the numerical rank test).
  side switch  : the entries that use side 1 (`positive = true`) are compared with the numerical computation for side 0 of
                 the same cut.

Writes
  <entries_out>  one line per entry:  L0 L1 L2 L3 L4 L5 offset selector side n W_dim quartets representative points
  <switch_out>   one line per entry that uses side 1, with the numerical figures for both sides of the cut

usage: python3 -I -B ledger_check.py <zip_or_dir> <numeric_unusable_list> <numeric_closure_cert_missing_list> <entries_out> <switch_out>
"""
import os
import re
import sys
import zipfile


class LeanText:
    """Text of the Lean sources: members of a .zip (read in memory, nothing is extracted) or files of a directory."""

    def __init__(self, path):
        self.zip = None
        self.dir = None
        if os.path.isdir(path):
            self.dir = path
            self.names = sorted(os.listdir(path))
        else:
            self.zip = zipfile.ZipFile(path)
            self.members = {}
            for info in self.zip.infolist():
                base = info.filename.rsplit("/", 1)[-1]
                if base in self.members:
                    raise SystemExit("two members with the same file name: " + base)
                self.members[base] = info
            self.names = sorted(self.members)

    def matching(self, pattern):
        return [n for n in self.names if re.fullmatch(pattern, n)]

    def read(self, name):
        if self.zip is None:
            with open(os.path.join(self.dir, name), encoding="utf-8") as f:
                return f.read()
        return self.zip.read(self.members[name]).decode("utf-8")


# ----- field, domain, linear algebra (own code) -----
def gmul(a, b):
    r = 0
    for i in range(4):
        if (b >> i) & 1:
            r ^= a << i
    for i in (6, 5, 4):
        if (r >> i) & 1:
            r ^= 0b10011 << (i - 4)
    return r


def trace(a):
    s, x = 0, a
    for _ in range(4):
        s ^= x
        x = gmul(x, x)
    return s & 1


def lam(n, z):
    return trace(gmul(n & 15, z & 15) ^ gmul(n >> 4, z >> 4))


def par(v):
    return bin(v).count("1") & 1


def rank(vs):
    basis = []
    for v in vs:
        for b in basis:
            if v ^ b < v:
                v ^= b
        if v:
            basis.append(v)
            basis.sort(reverse=True)
    return len(basis)


# ----- transliteration of the Lean definitions (Closure.lean, AllCases.lean, SliceProof.lean, SliceCover.lean) -----
def L_lincomb(bs, k):
    r = 0
    for b in bs:
        if k & 1:
            r ^= b
        k //= 2
    return r


def L_packed(bs, z):
    # iterative form of the recursive definition: the first list element owns the highest index bit
    v = 0
    size = 1
    for b in reversed(bs):
        m = (1 << size) - 1
        v = (v & m) | (((m ^ v) if (b >> z) & 1 else v) << size)
        size *= 2
    return v


def L_coverage(v, e, qs):
    bs = e + v
    cache = {}

    def pk(z):
        if z not in cache:
            cache[z] = L_packed(bs, z)
        return cache[z]

    bads = 0
    for (a, b, c, d) in qs:
        pa, pb, pc, pd = pk(a), pk(b), pk(c), pk(d)
        bads |= ((pa & pb) & (pc ^ pd)) | ((pc & pd) & (pa ^ pb))
    return (((1 << (2 ** len(v))) - 1) | bads) == (1 << (2 ** len(bs))) - 1


def L_evenAt(q, w):
    return not (((w >> q[0]) ^ (w >> q[1]) ^ (w >> q[2]) ^ (w >> q[3])) & 1)


def L_validate(A, G, units, extra, reconstruct, qs):
    v = [L_lincomb(G, u) for u in units] + A
    e = [L_lincomb(G, x) for x in extra]
    return (
        [L_lincomb(e + v, k) for k in reconstruct] == G
        and all(L_evenAt(q, w) for q in qs for w in v)
        and L_coverage(v, e, qs)
        and any(not L_evenAt(q, g) for g in G for q in qs)
    )


def L_chosen(ls, ids):
    return [ls[i] if i < len(ls) else 0 for i in ids]


def L_fixed(m, x):
    return (x & m == 0) or (x & m == m)


ENTRY = re.compile(
    r"\((\d+),⟨(\d+),(true|false),\[([\d,]*)\],\[([\d,]*)\],\[([\d,]*)\],⟨\[([\d,]*)\],\[([\d,]*)\],\[([\d,]*)\],\[((?:⟨\d+,\d+,\d+,\d+⟩,?)*)\]⟩⟩\)"
)
QUART = re.compile(r"⟨(\d+),(\d+),(\d+),(\d+)⟩")
CHUNKS = list(range(0, 256, 16))


def ints(s):
    return [int(x) for x in s.split(",")] if s else []


def read_list(path):
    """Lines 'L0 .. L5 ; key=value ; ...' -> dict (row text, offset, selector, side) -> fields."""
    out = {}
    for line in open(path, encoding="utf-8"):
        parts = [p.strip() for p in line.split(";")]
        kv = dict(p.split("=") for p in parts[1:])
        out[(parts[0], int(kv["offset"]), int(kv["selector"]), int(kv["side"]))] = kv
    return out


def main():
    src = LeanText(sys.argv[1])
    unusable = read_list(sys.argv[2])
    missing = read_list(sys.argv[3])
    f_entries = open(sys.argv[4], "w", encoding="utf-8")
    f_switch = open(sys.argv[5], "w", encoding="utf-8")
    f_switch.write("# entries of the Lean data that use side 1 of their cut, with the numerical computation for both sides\n")
    f_switch.write("# representative ; row ; offset ; n ; selector ; lean_side ; lean_points ; lean_W_dim ; lean_quartets ; "
                   "numeric_side0_points ; numeric_side0 ; numeric_side1\n")

    def numeric_status(key):
        if key in unusable:
            return "unusable"
        if key in missing:
            return "usable_without_closure_certificate"
        return "usable_with_closure_certificate"

    base_names = src.matching(r"SliceBase\d{3}\.lean")
    rep_ids = sorted(int(n[9:12]) for n in base_names)
    expected_checks = set("SliceCheck%03d_%03d.lean" % (r, k) for r in rep_ids for k in CHUNKS)
    found_checks = set(src.matching(r"SliceCheck\d+_\d+\.lean"))
    tot = dict(reps=0, entries=0, order_ok=0, es_ok=0, dimA9=0, rep_rank3=0, cut_agree=0, serves_own=0, serves_lean=0, indep_own=0,
               verified=0, good_lean=0, in_unusable=0, in_missing=0, missing_ok=0, sel_eq_n=0, sel_ne_n=0, sel_ne_n_at_n0=0, positive=0,
               quartets=0, maxq=0)
    wdim_hist = {}
    side_hist = {}
    problems = []
    if found_checks != expected_checks:
        problems.append("SliceCheck files: %d found, %d expected, %d unexpected, %d absent" % (
            len(found_checks), len(expected_checks), len(found_checks - expected_checks), len(expected_checks - found_checks)))
    sw_total = sw_unusable = sw_missing = sw_fine = 0
    stay_bad0 = 0
    bad1_cuts = bad1_cuts_lean_side0 = 0
    for rep in rep_ids:
        text = src.read("SliceBase%03d.lean" % rep)
        mrow = re.search(r"def row : Row := ⟨\[([\d,]+)\],(\d+),", text)
        pre, off = ints(mrow.group(1)), int(mrow.group(2))
        rowkey = " ".join(str(x) for x in pre)
        Lf = pre + [1, 16]
        pts = [z for z in range(256)
               if all((lam(Lf[2 * i], z) | (lam(Lf[2 * i + 1], z) << 1)) != ((off >> (2 * i)) & 3) for i in range(4))]
        m = sum(1 << z for z in pts)
        coords = [sum(1 << z for z in pts if (z >> j) & 1) for j in range(8)]
        goals = [sum(1 << z for z in pts if (gmul(z & 15, z >> 4) >> j) & 1) for j in range(4)]
        affine = [m] + coords
        tot["reps"] += 1
        dA = rank(affine)
        tot["dimA9"] += dA == 9
        tot["rep_rank3"] += (rank(affine + goals) - dA) == 3
        # the list used by the theorem of this representative is the 16 chunks in order
        es_expected = "def es := " + " ++ ".join("SliceCheck%03d_%03d.entries" % (rep, k) for k in CHUNKS)
        rep_text = src.read("SliceRep%03d.lean" % rep)
        if es_expected in rep_text.splitlines():
            tot["es_ok"] += 1
        else:
            problems.append("rep %d: SliceRep does not define es as the 16 chunks in order" % rep)
        entries = []
        for k in CHUNKS:
            t = src.read("SliceCheck%03d_%03d.lean" % (rep, k))
            lines = [l for l in t.splitlines() if l.startswith("def entries")]
            if len(lines) != 1:
                problems.append("rep %d chunk %d: %d definitions of entries" % (rep, k, len(lines)))
                continue
            line = lines[0]
            found = ENTRY.findall(line)
            # every character of the list must be accounted for by the pattern
            body = line[line.index(":= [") + 4: line.rindex("]")]
            rebuilt = ",".join("(%s,⟨%s,%s,[%s],[%s],[%s],⟨[%s],[%s],[%s],[%s]⟩⟩)" % e for e in found)
            if rebuilt != body:
                problems.append("rep %d chunk %d: entry list not fully parsed" % (rep, k))
            entries += found
        if [int(e[0]) for e in entries] == list(range(256)):
            tot["order_ok"] += 1
        else:
            problems.append("rep %d: entry numbers are not 0..255 in order" % rep)
        lean_side_of_cut = {}
        for e in entries:
            n, sel, positive = int(e[0]), int(e[1]), e[2] == "true"
            baseIDs, goalIDs, baseRec = ints(e[3]), ints(e[4]), ints(e[5])
            units, extra, reconstruct = ints(e[6]), ints(e[7]), ints(e[8])
            qs = [tuple(int(x) for x in q) for q in QUART.findall(e[9])]
            side = 1 if positive else 0
            tot["entries"] += 1
            lean_side_of_cut.setdefault(sel, set()).add(side)
            # cut: Lean definition and the numerical definition
            x = L_lincomb(affine, 2 * sel)
            cm = x if positive else x ^ m
            cut_pts = [z for z in pts if par(sel & z) == side]
            own_cm = sum(1 << z for z in cut_pts)
            tot["cut_agree"] += cm == own_cm
            if cm != own_cm:
                problems.append("rep %d n %d: cut differs from the numerical definition" % (rep, n))
            # serves
            serves_lean = L_fixed(cm, L_lincomb(affine, 2 * n)) and L_fixed(cm, L_lincomb(affine, 2 * n + 1))
            serves_own = len(cut_pts) > 0 and len(set(par(n & z) for z in cut_pts)) == 1
            tot["serves_own"] += serves_own
            tot["serves_lean"] += serves_lean
            # verified
            A = [a & cm for a in affine]
            G = [g & cm for g in goals]
            B = L_chosen(A, baseIDs)
            H = L_chosen(G, goalIDs)
            indep = rank(H + B) == len(H + B)
            tot["indep_own"] += indep and len(H) == 3
            verified = (
                [L_lincomb(B, k) for k in baseRec] == A
                and all(h in G for h in H)
                and len(H) == 3
                and indep
                and L_validate(B, H, units, extra, reconstruct, qs)
            )
            tot["verified"] += verified
            good = verified and serves_lean
            tot["good_lean"] += good
            if not good or not serves_own:
                problems.append("rep %d n %d sel %d side %d: verified=%s serves(lean)=%s serves(own)=%s" %
                                (rep, n, sel, side, verified, serves_lean, serves_own))
            wdim = rank(B + [L_lincomb(H, u) for u in units]) - rank(B)
            wdim_hist[wdim] = wdim_hist.get(wdim, 0) + 1
            key = (rowkey, off, sel, side)
            if key in unusable:
                tot["in_unusable"] += 1
                problems.append("rep %d n %d sel %d side %d: this half is UNUSABLE in the numerical computation" % (rep, n, sel, side))
            if key in missing:
                tot["in_missing"] += 1
                need = missing[key]["smallest_working_W_dim"]
                if need != "none" and wdim >= int(need):
                    tot["missing_ok"] += 1
                else:
                    problems.append("rep %d n %d sel %d side %d: W has %d extra directions, the numerical computation needs %s" %
                                    (rep, n, sel, side, wdim, need))
            f_entries.write("%s %d %d %d %d %d %d %d %d\n" % (rowkey, off, sel, side, n, wdim, len(qs), rep, len(cut_pts)))
            if sel == n:
                tot["sel_eq_n"] += 1
            else:
                tot["sel_ne_n"] += 1
                tot["sel_ne_n_at_n0"] += n == 0
            tot["positive"] += positive
            tot["quartets"] += len(qs)
            tot["maxq"] = max(tot["maxq"], len(qs))
            side_hist[(len(cut_pts), side)] = side_hist.get((len(cut_pts), side), 0) + 1
            # side switch: what does the numerical computation say about side 0 of the cut this entry uses?
            s0 = numeric_status((rowkey, off, sel, 0))
            s1 = numeric_status((rowkey, off, sel, 1)) if sel != 0 else "empty"
            if positive:
                sw_total += 1
                sw_unusable += s0 == "unusable"
                sw_missing += s0 == "usable_without_closure_certificate"
                sw_fine += s0 == "usable_with_closure_certificate"
                side0_points = sum(1 for z in pts if par(sel & z) == 0)
                f_switch.write("%d ; %s ; %d ; %d ; %d ; %d ; %d ; %d ; %d ; %d ; %s ; %s\n" % (
                    rep, rowkey, off, n, sel, side, len(cut_pts), wdim, len(qs), side0_points, s0, s1))
            elif s0 != "usable_with_closure_certificate":
                stay_bad0 += 1
        # cuts of this representative whose side 1 fails in the numerical computation
        for sel in range(1, 256):
            if numeric_status((rowkey, off, sel, 1)) != "usable_with_closure_certificate":
                bad1_cuts += 1
                if lean_side_of_cut.get(sel) == {0}:
                    bad1_cuts_lean_side0 += 1
    f_entries.close()
    f_switch.close()

    print("representatives:", tot["reps"], "; entries:", tot["entries"])
    print("representatives whose domain has dim A = 9:", tot["dimA9"], "; with three target directions:", tot["rep_rank3"])
    print("representatives whose 256 entries are numbered 0..255 in order:", tot["order_ok"],
          "; whose theorem uses exactly the 16 chunk lists in order:", tot["es_ok"])
    print("entries: cut equal to the numerical definition (X with L_selector = side):", tot["cut_agree"])
    print("entries: L_n constant on the cut (own check):", tot["serves_own"], "; Lean `serves` re-evaluated true:", tot["serves_lean"])
    print("entries: three chosen goals independent modulo the affine functions on the cut (own check):", tot["indep_own"])
    print("entries: Lean `verified` re-evaluated true:", tot["verified"], "; Lean `Good` re-evaluated true:", tot["good_lean"])
    print("entries on a half that is unusable in the numerical computation:", tot["in_unusable"])
    print("entries on a half without a W = closure certificate in the numerical computation:", tot["in_missing"],
          "; of these with a large enough W:", tot["missing_ok"])
    print("entries with selector = n:", tot["sel_eq_n"], "; with selector != n:", tot["sel_ne_n"], "; of these at n = 0:", tot["sel_ne_n_at_n0"])
    print("quartets: total", tot["quartets"], "; longest list:", tot["maxq"])
    print("entries by dimension of W over the affine functions:", dict(sorted(wdim_hist.items())))
    print("entries by (points of the half, side):", " ".join("%d/%d=%d" % (k[0], k[1], v) for k, v in sorted(side_hist.items())))
    print()
    print("SIDE SWITCH")
    print("entries that use side 1 in the Lean data:", sw_total)
    print("  the numerical computation for side 0 of the same cut: unusable", sw_unusable, "; usable but no W = closure certificate", sw_missing,
          "; usable with a W = closure certificate", sw_fine)
    print("entries that use side 0 in the Lean data although side 0 fails in the numerical computation:", stay_bad0)
    print("summary: both =", sw_unusable + sw_missing, "; lean_only =", sw_fine, "; numeric_only =", stay_bad0)
    print("cuts (representative, selector) whose side 1 fails in the numerical computation:", bad1_cuts,
          "; the Lean data uses only side 0 there:", bad1_cuts_lean_side0)
    print()
    print("PROBLEMS", len(problems))
    for p in problems[:40]:
        print("  " + p)


if __name__ == "__main__":
    main()
