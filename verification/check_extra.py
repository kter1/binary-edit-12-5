"""Check the supplementary records without running the searches."""
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from check import check


def require(value, label):
    if not value:
        raise SystemExit("FAIL " + label)


summary = (HERE / "prefix16.log").read_text()
rows = re.findall(r"^k .*", summary, re.M)
require(rows == [
    "k 9 target 16 stride 1 off 0 first sets 2154217740 eligible 2142012697 "
    "pool total 71798616772 completed 2909"
], "size-16 prefix totals")
require(re.findall(r"^jobs .*", summary, re.M) == ["jobs 404987"] and
        "./search 9 16 6 1 0" in summary.splitlines() and
        re.findall(r"^Exit status ([0-9]+)", summary, re.M) == ["0"], "size-16 run")
words = (HERE / "prefix16-witness.txt").read_text().split()
check(words, 16)
require(sum(w[0] == "0" for w in words) == 9, "size-16 split")
controls = (HERE / "controls.log").read_text().splitlines()
short = [f"length {n} target {k+i} exists {i==0}"
         for n, k in [(8,4), (9,5), (10,8)] for i in (0,1)]
require(controls == short + [
    "prefix first choices 1439, jobs 404987, suffix roots 1487",
    "PASS reconstructed partition counts from all 11-bit pairs",
    "groups 5822777 opposite pool 235600790 all pool 236114710",
    "opposite only: seven 47 eight 0",
    "either class: seven 47 eight 0",
    "PASS both routines agree with uncolored enumeration on this family",
    "PASS original routines accept seven and reject eight",
    "PASS detected one extra color in prefix partner",
    "PASS detected one extra color in suffix finish",
], "supplementary controls")
print("PASS archived supplementary results and 9+7 witness. No new search ran.")
