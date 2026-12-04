"""Recalculate the numerical supplement using C++17 and the Python standard library."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
INPUT = ROOT / "inputs"
SOURCE = ROOT / "src"
INPUT_HASHES = {
    "prefixes.txt": "71dbd43ff78abbd263d69a7a43495e9abe0d42ee54047e236eece1041f99aadc",
    "unusable.txt": "85bc76c15a55c07d3680010e2446a2614dbba224eb4dad490cb4af97cfdbfba4",
    "missing-certificate.txt": "d859352b5ec692f5f63f0ab73d962f311d8d609fed811eb30b073b67bc731df4",
}


def require(condition, description):
    if not condition:
        raise ValueError(description)


def numeric_rows(path):
    return [tuple(map(int, line.split())) for line in path.read_text().splitlines()]


def exception_set(path, reference):
    """Compare the common fields of a recomputed list and its reference table."""
    records = set()
    for line in path.read_text().splitlines():
        columns = line.split(" ; ")
        prefix = tuple(map(int, columns[0].split()))
        offset = int(columns[1]) if reference else int(columns[1].split("=")[1])
        fields = dict(term.split("=") for term in columns[2:])
        selector = int(fields["n" if reference else "selector"])
        side = int(fields.get("unusable_side", fields.get("side")))
        key = (prefix, offset, selector, side)
        if "smallest_working_W_dim" in fields:
            key += tuple(int(fields[name]) for name in
                         ("points", "closure_dim", "uncovered", "smallest_working_W_dim"))
        elif reference:
            require(int(fields["usable_side"]) == 1 - side, "opposite side mismatch")
        if not reference:
            require(fields["other_side"] == "usable_with_closure_certificate", "opposite half differs")
        require(key not in records, "duplicate exception")
        records.add(key)
    return records


def check_inputs(archive):
    for filename, expected in INPUT_HASHES.items():
        require(sha256((INPUT / filename).read_bytes()).hexdigest() == expected, "input differs: " + filename)
    with ZipFile(archive) as bundle:
        manifest = json.loads(bundle.read("manifest.json"))
        require(manifest["roots"] == ["ExactMinimum"], "unexpected proof root")
        for module, digest in manifest["sha256"].items():
            require(sha256(bundle.read(module + ".lean")).hexdigest() == digest, "source differs: " + module)
    prefixes = numeric_rows(INPUT / "prefixes.txt")
    require(len(prefixes) == len(set(prefixes)) == 17424, "prefix list differs")
    return len(prefixes)


def check_half_totals(logs, report):
    totals = Counter()
    for log in logs:
        sums = [line for line in log.read_text().splitlines() if line.startswith("SUM ")]
        require(len(sums) == 1, "missing shard totals")
        counts = {key: int(value) for key, value in re.findall(r"(\w+)=(-?\d+)", sums[0])}
        totals.update(counts)
    expected = {
        "rows3": 8960, "halves": 4578560, "usable": 4577168, "cert0": 4571816,
        "certBigOnly": 5352, "certNone": 0, "pairs_cert0": 2293760,
        "rows_cert0": 8960, "vmismatch": 0, "vforeign_pass": 0,
    }
    for key, count in expected.items():
        require(key in totals and totals[key] == count, "unexpected total: " + key)
    require(report.read_text().splitlines()[-1] == "lines not understood: 0", "unrecognized output")
    return totals


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path, help="a new directory for this run")
    parser.add_argument("--sources", type=Path, default=ROOT / "../../verification/exact-nine-sources.zip")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--cxx", default="c++", help="C++17 compiler executable")
    args = parser.parse_args()
    require(args.jobs > 0, "jobs must be positive")
    archive = args.sources.resolve(strict=True)
    prefix_count = check_inputs(archive)
    work = args.work.resolve()
    work.mkdir()
    bins = work / "bin"
    bins.mkdir()

    def run(label, command):
        with (work / (label + ".txt")).open("w") as output:
            subprocess.run(command, stdout=output, check=True)

    def compile_program(name):
        subprocess.run([args.cxx, "-O2", "-std=c++17", SOURCE / (name + ".cpp"), "-o", bins / name], check=True)

    python = [sys.executable, "-I", "-B"]
    prefixes = INPUT / "prefixes.txt"
    with ThreadPoolExecutor(args.jobs) as pool:
        print("Compiling the numerical checks.", flush=True)
        list(pool.map(compile_program, ["rows_list", "cert_full", "coset_check"]))

        print("Counting rows and checking the half-domains.", flush=True)
        def shard(i):
            run("halves-" + str(i), [bins / "cert_full", prefixes, str(args.jobs), str(i), "50"])

        shards = [pool.submit(shard, i) for i in range(args.jobs)]
        run("rows", [bins / "rows_list", prefixes])
        for future in shards:
            future.result()
        unusable = work / "unusable.txt"
        missing = work / "missing-certificate.txt"
        groups = [work / ("halves-" + str(i) + ".txt") for i in range(args.jobs)]
        run("halves", python + [SOURCE / "summarize_cert_full.py", unusable, missing, *groups])
        totals = check_half_totals(groups, work / "halves.txt")
        for table, size in [(unusable, 1392), (missing, 5352)]:
            actual = exception_set(table, False)
            require(len(actual) == size and actual == exception_set(INPUT / table.name, True),
                    "exception sets differ: " + table.name)

        rows = numeric_rows(work / "rows.txt")
        require(len({r[:7] for r in rows}) == len(rows) == 19344, "row count")
        distribution = Counter((r[7], r[8]) for r in rows)
        require(distribution == {(3, 0): 8960, (4, 0): 3436, (4, 1): 5836, (4, 2): 1112}, "row distribution")

        print("Checking the proof tables and counting product classes.", flush=True)
        reps = work / "representatives.txt"
        routes = work / "routes.txt"
        run("compare-rows", python + [SOURCE / "rows_compare.py", archive, work / "rows.txt",
                                      unusable, missing, reps, routes])
        row_report = (work / "compare-rows.txt").read_text()
        require("same set of rows: True" in row_report and "False" not in row_report and
                "structural oddities: 0" in row_report and "different: 0" in row_report, "row comparison differs")
        ledger = pool.submit(run, "compare-slices", python + [SOURCE / "ledger_check.py", archive, unusable,
                             missing, work / "entries.txt", work / "switches.txt"])

        representatives = numeric_rows(reps)
        route_data = numeric_rows(routes)
        weights = Counter(row[-1] for row in route_data)
        require(len({row[:-1] for row in route_data}) == len(route_data) == 8960, "route count")
        require(len(representatives) == 118 and {r[0] for r in representatives} == set(range(118)),
                "representative count")

        def count_classes(row):
            number, *values, weight = row
            require(weight == weights[number], "route weight differs")
            require(len(values) == 7 and all(0 <= v < 256 for v in values), "invalid row")
            label = "product-classes-" + str(number)
            run(label, [bins / "coset_check", *map(str, values), "0"])
            report = (work / (label + ".txt")).read_text()
            require("nonzero classes: 10035 ; classes inside T: 0" in report and
                    "rank of targets modulo B = 3 : 10035 classes" in report, "class count")
            histogram = {int(k): int(v) for k, v in
                         re.findall(r"^additional directions = (\d+) : (\d+) classes$", report, re.M)}
            require(sum(histogram.values()) == 10035, "histogram total")
            return {k: v * weight for k, v in histogram.items()}

        aggregate = Counter()
        for histogram in pool.map(count_classes, representatives):
            aggregate.update(histogram)
        require(aggregate == {0: 89820800, 1: 92800}, "weighted class distribution differs")
        ledger.result()
        slice_report = (work / "compare-slices.txt").read_text().splitlines()
        require("PROBLEMS 0" in slice_report and
                "entries: Lean `verified` re-evaluated true: 30208 ; Lean `Good` re-evaluated true: 30208" in slice_report and
                "summary: both = 97 ; lean_only = 0 ; numeric_only = 0" in slice_report, "slice comparison differs")

    entries = numeric_rows(work / "entries.txt")
    require(len(entries) == len({(e[12], e[9]) for e in entries}) == 30208, "slice entry count")
    switches = [line.split(" ; ") for line in (work / "switches.txt").read_text().splitlines() if not line.startswith("#")]
    switched = Counter(row[-2] for row in switches)
    require(switched == {"unusable": 36, "usable_without_closure_certificate": 61}, "switch reasons differ")
    result = {
        "prefixes": prefix_count, "rows": len(rows), "three_direction_rows": totals["rows3"],
        "half_domains_including_empty": totals["rows3"] * 512, "nonempty_half_domains": totals["halves"],
        "unusable_half_domains": totals["halves"] - totals["usable"],
        "missing_closure_certificates": totals["certBigOnly"], "representatives": len(representatives),
        "slice_entries": len(entries), "switched": len(switches), "unusable_side_zero": switched["unusable"],
        "closure_certificate_missing_side_zero": switched["usable_without_closure_certificate"],
        "weighted_product_classes": dict(aggregate), "proof_archive_sha256": sha256(archive.read_bytes()).hexdigest(),
    }
    (work / "summary.json").write_text(json.dumps(result, indent=2) + "\n")
    print("Numerical checks passed. See summary.json in the run directory.", flush=True)


if __name__ == "__main__":
    main()
