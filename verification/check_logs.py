"""Check the archived counts and original inputs. No search is run here."""
from hashlib import sha256
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
from reproduce import EXPECTED_ROWS, verify_summaries


def require(ok, message):
    if not ok:
        raise SystemExit("FAIL " + message)


manifest = (HERE / "rc1-SHA256SUMS").read_bytes()
require(sha256(manifest).hexdigest() ==
        "dd73de937f168fa9f6974b7e05d128e03ece8328bcf6735390bac04d4ed02b64",
        "RC1 manifest digest")
original = [line.split("  ", 1) for line in manifest.decode().splitlines()]
changed = {path for digest, path in original
           if sha256((ROOT / path).read_bytes()).hexdigest() != digest}
require(changed == {"CITATION.cff", "README.md", "package.py", "paper/render.py",
                    "paper/manuscript.md", "output/pdf/binary-edit-12-5.pdf"},
        "unexpected difference from RC1")
print("PASS all 33 unchanged RC1 files match, including the full search inputs")

for path in (ROOT / "logs/release.txt", HERE / "linux.log"):
    log = path.read_text()
    if path.name == "linux.log":
        require("8768e8a8d02833ef3d7bd5696134198ce8a45733d9a624c1599c1909a13ecb77"
                "  binary-edit-12-5-1.0.0-rc1.zip" in log, "archive identity")
        require(all(name + ": OK" in log.splitlines() for _, name in original),
                "Linux pre-run check")
        require("Harness exit status 0, elapsed 1781 s" in log and
                "PASS post-run integrity, all 39 files and unchanged inventory" in log,
                "Linux exit or integrity check")
    marker = "Starting fresh exhaustive runs\n"
    require(log.count(marker) == 1, "fresh search section")
    full = log.split(marker)[1]
    start = "+ crosscheck 17 6 1 0\n"
    require(full.startswith("+ search 9 17 6 1 0 all\n") and full.count(start) == 1,
            "full search commands")
    first, last = full.split(start)
    require("PASS fresh prefix and suffix searches both exclude 17" in last.splitlines(),
            "missing full run conclusion")
    print(path.relative_to(ROOT))
    verify_summaries(first, last)

c = (HERE / "run17.log").read_text()
lines = [line for line in c.splitlines() if line.startswith("T=")]
require(len(lines) == len(EXPECTED_ROWS), "C case count")
for line, (k, groups, enough, total, hits) in zip(lines, EXPECTED_ROWS):
    prefix = (f"T=17 a={k} b={17-k}: first-0 cliques={groups}  sum|Q|={total}  "
              f"|Q|>=b:{enough}  ")
    require(line.startswith(prefix) and
            re.match(rf"cap-feasible:\d+  completions={hits}  nodesA=", line[len(prefix):]),
            f"C row {k}")
require("N=12 conflicting pairs=3339585" in c.splitlines() and "FOUND" not in c and
        "no 12-clique among first-0 words, so no larger first-0 class exists" in c and
        [x for x in c.splitlines() if x.startswith("RESULT:")] ==
        ["RESULT: no code of size 17 (all class sizes covered)"], "C result")
print("PASS C group counts, pool counts and sums, and zero restricted completions")
print("Compared archived records only. No new search ran.")
