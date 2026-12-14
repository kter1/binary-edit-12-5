"""Build in a temporary directory. Use --full for the two exhaustive passes."""
import argparse
import os
from pathlib import Path
import platform
import re
import subprocess
from tempfile import TemporaryDirectory

from check import check
from test_graphs import test_graphs

HERE = Path(__file__).resolve().parent

# Regression targets only. Neither search reads the reference counts.
# Group size, count, enough opposite candidates, pool sum, successful groups.
EXPECTED_ROWS = [
    (9, 2154217740, 2133880827, 71798616772, 0),
    (10, 9619828, 8524536, 159214011, 0),
    (11, 7064, 4137, 55404, 0),
    (12, 0, 0, 0, 0),
]


def run(binary, *args):
    """Echo progress without discarding the summary needed for checks."""
    print("+", binary.name, *args, flush=True)
    with TemporaryDirectory() as output:
        path = Path(output) / "words.txt"
        with path.open("w") as stream:
            proc = subprocess.Popen(
                [str(binary), *map(str, args)], text=True,
                stdout=stream, stderr=subprocess.PIPE,
            )
            lines = []
            for line in proc.stderr:
                print(line, end="", flush=True)
                lines.append(line)
            if proc.wait():
                raise SystemExit(f"{binary.name} failed with status {proc.returncode}")
        return path.read_text().split(), "".join(lines)


def verify_summaries(first, other):
    """The reversal bijection preserves both 9-set and partner-pool totals."""
    if 'SYNTHETIC GRAPH ONLY' in first + other:
        raise SystemExit("Test graph output cannot verify the edit-code bound")
    rows = re.findall(
        r"^k (\d+) target 17 stride 1 off 0 first sets (\d+) eligible (\d+) "
        r"pool total (\d+) completed (\d+)$", first, re.M,
    )
    suffix = re.findall(
        r"^target 17 stride 1 off 0 groups (\d+) pool (\d+) hits (\d+) seconds ",
        other, re.M,
    )
    if [r[0] for r in rows] != ["9", "10", "11", "12"] or len(suffix) != 1:
        raise SystemExit("Incomplete search summaries")
    if not re.search(r"^finished seconds ", first, re.M):
        raise SystemExit("Missing prefix completion line")
    if rows[-1][1] != "0" or any(r[-1] != "0" for r in rows) or suffix[0][2] != "0":
        raise SystemExit("A search reported an extension or a 12-word prefix group")
    if int(rows[0][1]) == 0 or (rows[0][1], rows[0][3]) != suffix[0][:2]:
        raise SystemExit("Prefix and suffix totals disagree")
    got = [tuple(map(int, row)) for row in rows]
    if got != EXPECTED_ROWS:
        raise SystemExit(f"Prefix counts differ from the reference rows: {got}")
    if (re.findall(r"^jobs (\d+)$", first, re.M) != ["404987"] or
            re.findall(r"^roots (\d+)$", other, re.M) != ["1487"]):
        raise SystemExit("Job or root count differs from the reference run")
    print("PASS all four prefix rows, suffix totals, jobs and roots match the reference")


def check_saved_runs():
    """Check the archived runs without confusing them with a new computation."""
    logs = HERE / "logs"
    print("Checking archived summaries only")
    verify_summaries((logs / "prefix.txt").read_text(), (logs / "suffix.txt").read_text())
    original = (logs / "reproduction.txt").read_text()
    prefix = original.split("+ search 9 17 6 1 0 all\n")[-1]
    first, marker, other = prefix.partition("+ crosscheck 17 6 1 0\n")
    if not marker:
        raise SystemExit("Missing complete search commands in original log")
    verify_summaries(first, other)
    for k, count, *_ in EXPECTED_ROWS[1:3]:
        damaged = first.replace(f"first sets {count} ", "first sets 0 ")
        try:
            verify_summaries(damaged, other)
        except SystemExit as exc:
            if "Prefix counts differ" not in str(exc):
                raise
        else:
            raise SystemExit(f"Failed to reject altered size-{k} count")
    print("PASS rejected damaged size-10 and size-11 summaries")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--threads", type=int, choices=range(1, 9), default=6)
    args = parser.parse_args()
    print("Environment", platform.system(), platform.machine(), "Python", platform.python_version())
    print(subprocess.check_output([os.environ.get("CXX", "c++"), "--version"],
                                  text=True).splitlines()[0])
    hist = check((HERE / "code16.txt").read_text().split(), 16)
    if hist != {5: 64, 6: 35, 7: 10, 8: 8, 9: 1, 11: 2}:
        raise SystemExit("Table 1 distance histogram changed")
    check_saved_runs()
    test_graphs()
    with TemporaryDirectory() as d:
        prefix, suffix, audit = [Path(d) / s for s in ("search", "crosscheck", "audit")]
        for exe in (prefix, suffix, audit):
            subprocess.run([
                os.environ.get("CXX", "c++"), "-O3", "-std=c++17", "-pthread",
                str(HERE / (exe.name + ".cpp")), "-o", str(exe),
            ], check=True)
        subprocess.run([str(audit)], check=True)
        check(run(prefix, 9, 16, args.threads, 1000, 73)[0], 16)
        check(run(suffix, 16, args.threads, 500, 31)[0], 16)
        if not args.full:
            print("Control tests only. Use --full for exhaustive verification.")
            return
        print("Starting fresh exhaustive runs")
        w1, first = run(prefix, 9, 17, args.threads, 1, 0, "all")
        w2, other = run(suffix, 17, args.threads, 1, 0)
        for words in (w1, w2):
            if words:
                print(*words, sep="\n")
                check(words, 17)
                raise SystemExit("A valid size-17 witness was found")
        verify_summaries(first, other)
        print("PASS fresh prefix and suffix searches both exclude 17")


if __name__ == "__main__":
    main()
