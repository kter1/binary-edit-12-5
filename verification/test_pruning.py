"""Do the real nine-word input and the plain decision test expose overpruning?

Deliberately introduce one defect at a time in disposable copies. No change to
the solver sources, and no result here contributes to the upper bound.
"""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]


def edit(text, key, replacement):
    if text.count(key) != 1:
        raise SystemExit("Unexpected source at " + key)
    return text.replace(key, replacement)


def main():
    prefix = (ROOT / "search.cpp").read_text()
    suffix = (ROOT / "crosscheck.cpp").read_text()
    test = edit((ROOT / "verification/plain.cpp").read_text(),
                "    enumerate(a,p,common);", """    Bits ref;
    ref.set();
    for (int v : example) ref &= adj[v];
    compare_pools(example, ref);""")
    bad_prefix = edit(prefix, "if (k <= 1)", "if (k <= 0)")
    bad_suffix = edit(suffix, "uncover<64>(left, need - 1, start);",
                      "uncover<64>(left, need, start);")
    for p, s, expected in [(prefix, suffix, None),
                           (bad_prefix, suffix, "prefix partner"),
                           (prefix, bad_suffix, "suffix finish")]:
        with TemporaryDirectory() as folder:
            work = Path(folder)
            (work / "search.cpp").write_text(p)
            (work / "crosscheck.cpp").write_text(s)
            src = work / "verification/plain.cpp"
            src.parent.mkdir()
            src.write_text(test)
            binary = work / "test"
            subprocess.run([os.getenv("CXX", "c++"), "-O3", "-std=c++17",
                            "-pthread", str(src), "-o", str(binary)], check=True)
            result = subprocess.run([str(binary)], cwd=ROOT, capture_output=True, text=True)
            if expected is None:
                if (result.returncode or "PASS both routines" not in result.stdout or
                        "groups 1 opposite pool 53 all pool 53" not in result.stdout):
                    raise SystemExit("Baseline failed " + result.stderr)
                print("PASS original routines accept seven and reject eight")
            else:
                error = "FAIL " + expected + " after 1 groups"
                if result.returncode != 1 or error not in result.stderr.splitlines():
                    raise SystemExit("Missing specific failure for " + expected)
                print("PASS detected one extra color in " + expected)


if __name__ == "__main__":
    main()
