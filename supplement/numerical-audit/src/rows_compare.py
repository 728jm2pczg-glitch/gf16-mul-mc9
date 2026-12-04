#!/usr/bin/env python3
"""Compare the row ledger of the final Lean sources with the numerical enumeration (the Lean files are read as text only).

1. Rows: every `def rK : Row` of the AllCasesFull modules against the numerical list of 19,344 rows.
2. Treatment: rows proved through `hard_routed` (transport to a slice representative) must be exactly the numerical rows
   with three target directions; rows proved through `hard_entry` exactly the numerical rows with four.
3. Representatives: the SliceBase rows must be rows with three directions.
4. Consistency probe of the routing (not a proof): the numerical per-row figures (number of unusable half-domains, number
   and kinds of half-domains without a closure certificate) are compared between each routed row and its
   representative. A symmetry of the problem preserves them.

Also writes two small tables taken from the Lean text:
  <reps_out>    one line per representative:  number L0 L1 L2 L3 L4 L5 offset rows_routed_to_it
  <routes_out>  one line per routed row:      L0 L1 L2 L3 L4 L5 offset representative_number

usage: python3 -I -B rows_compare.py <zip_or_dir> <numeric_rows> <numeric_unusable_list> <numeric_closure_cert_missing_list> <reps_out> <routes_out>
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


def read_list(path):
    """Lines 'L0 .. L5 ; key=value ; ...' -> list of ((row, offset), dict)."""
    out = []
    for line in open(path, encoding="utf-8"):
        parts = [p.strip() for p in line.split(";")]
        kv = dict(p.split("=") for p in parts[1:])
        out.append(((tuple(int(x) for x in parts[0].split()), int(kv["offset"])), kv))
    return out


def main():
    src = LeanText(sys.argv[1])
    f_rows, f_unusable, f_missing, f_reps, f_routes = sys.argv[2:7]
    computed = {}
    for line in open(f_rows, encoding="utf-8"):
        v = [int(x) for x in line.split()]
        computed[(tuple(v[:6]), v[6])] = (v[7], v[8])
    inv = {}
    for key, kv in read_list(f_unusable):
        d = inv.setdefault(key, {})
        d["unusable"] = d.get("unusable", 0) + 1
    for key, kv in read_list(f_missing):
        tag = "missing_p%s_c%s_u%s_w%s" % (kv["points"], kv["closure_dim"], kv["uncovered"], kv["smallest_working_W_dim"])
        d = inv.setdefault(key, {})
        d[tag] = d.get(tag, 0) + 1

    rowdef = re.compile(r"^def r(\d+) : Row := ⟨\[([\d,]+)\],(\d+),", re.M)
    routed = re.compile(r"private theorem case(\d+) : Hard r(\d+) := hard_routed OrbitLink(\d+)\.link(\d+) SliceRep(\d+)\.no_four")
    entry = re.compile(r"private theorem case(\d+) : Hard r(\d+) := hard_entry RankBatch(\d+)\.entries")
    reps = {}
    for name in src.matching(r"SliceBase\d+\.lean"):
        k = int(re.fullmatch(r"SliceBase(\d+)\.lean", name).group(1))
        m = re.search(r"def row : Row := ⟨\[([\d,]+)\],(\d+),", src.read(name))
        reps[k] = (tuple(int(x) for x in m.group(1).split(",")), int(m.group(2)))
    theirs = {}
    kinds = {}
    route_of = {}
    odd = []
    cut_batches = src.matching(r"CutBatch\d+\.lean")
    for name in cut_batches:
        batch = re.fullmatch(r"CutBatch(\d+)\.lean", name).group(1)
        rows = {}
        for m in rowdef.finditer(src.read("AllCasesFull%s.lean" % batch)):
            rows[int(m.group(1))] = (tuple(int(x) for x in m.group(2).split(",")), int(m.group(3)))
        text = src.read(name)
        seen = set()
        for m in routed.finditer(text):
            c, r, lb, lk, rep = int(m.group(1)), int(m.group(2)), m.group(3), int(m.group(4)), int(m.group(5))
            if c != r or lk != r or lb != batch:
                odd.append("batch %s case %d: indices differ" % (batch, c))
            kinds[rows[r]] = "routed"
            route_of[rows[r]] = rep
            seen.add(r)
        for m in entry.finditer(text):
            c, r, rb = int(m.group(1)), int(m.group(2)), m.group(3)
            if c != r or rb != batch:
                odd.append("batch %s case %d: indices differ" % (batch, c))
            kinds[rows[r]] = "entry"
            seen.add(r)
        if text.count("private theorem case") != len(seen):
            odd.append("batch %s: a case line was not understood" % batch)
        if seen != set(rows):
            odd.append("batch %s: %d rows defined, %d proved" % (batch, len(rows), len(seen)))
        for k, v in rows.items():
            if v in theirs:
                odd.append("row repeated: %s" % (v,))
            theirs[v] = (batch, k)
    all_full = src.matching(r"AllCasesFull\d+\.lean")
    print("Lean files read: CutBatch", len(cut_batches), "; AllCasesFull", len(all_full), "; SliceBase", len(reps))
    if len(all_full) != len(cut_batches):
        odd.append("number of AllCasesFull files differs from number of CutBatch files")
    print("rows in the Lean ledger:", len(theirs), "; rows in the numerical enumeration:", len(computed))
    print("same set of rows:", set(theirs) == set(computed), "; only Lean:", len(set(theirs) - set(computed)), "; only computed:", len(set(computed) - set(theirs)))
    r3 = set(k for k, v in computed.items() if v[0] == 3)
    r4 = set(k for k, v in computed.items() if v[0] == 4)
    routed_rows = set(k for k, v in kinds.items() if v == "routed")
    entry_rows = set(k for k, v in kinds.items() if v == "entry")
    print("routed to a slice representative:", len(routed_rows), "; equal to the numerical rows with three directions:", routed_rows == r3)
    print("proved by the four-direction route:", len(entry_rows), "; equal to the numerical rows with four directions:", entry_rows == r4)
    print("representatives:", len(reps), "; distinct:", len(set(reps.values())), "; all are rows with three directions:",
          all(v in r3 for v in reps.values()))
    used = set(route_of.values())
    print("representatives used by routed rows:", len(used), "; every representative is used:", used == set(reps))
    self_routed = sum(1 for k, v in reps.items() if route_of.get(v) == k)
    print("representatives whose own row is routed to themselves:", self_routed)
    sizes = {}
    for v in route_of.values():
        sizes[v] = sizes.get(v, 0) + 1
    hist = {}
    for v in sizes.values():
        hist[v] = hist.get(v, 0) + 1
    print("class sizes (rows per representative -> number of representatives):", dict(sorted(hist.items())),
          "; sum of sizes:", sum(sizes.values()))
    same = diff = 0
    examples = []
    for row in sorted(route_of):
        rep = route_of[row]
        a, b = inv.get(row, {}), inv.get(reps[rep], {})
        if a == b:
            same += 1
        else:
            diff += 1
            if len(examples) < 5:
                examples.append((row, a, reps[rep], b))
    print("routing probe: rows whose figures equal those of their representative:", same, "; different:", diff)
    for e in examples:
        print("  DIFFERENT", e)
    profiles = {}
    for rep, row in reps.items():
        key = tuple(sorted(inv.get(row, {}).items()))
        profiles[key] = profiles.get(key, 0) + 1
    print("distinct figure profiles among representatives:", len(profiles))
    for key, n in sorted(profiles.items()):
        print("  %3d representatives: %s" % (n, dict(key) if key else "no half in either list"))
    print("structural oddities:", len(odd))
    for o in odd[:10]:
        print("  ", o)

    with open(f_reps, "w", encoding="utf-8") as f:
        for k in sorted(reps):
            f.write("%d %s %d %d\n" % (k, " ".join(str(x) for x in reps[k][0]), reps[k][1], sizes.get(k, 0)))
    with open(f_routes, "w", encoding="utf-8") as f:
        for row in sorted(route_of):
            f.write("%s %d %d\n" % (" ".join(str(x) for x in row[0]), row[1], route_of[row]))


if __name__ == "__main__":
    main()
