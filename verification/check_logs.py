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
revised = {
    "benchmark/README.md": "9459fb93c799477f3d4d05835f5a15f6f3925f0aea2c7302a66153bf9b7462e9",
    "method.md": "fe225eeec8cb00da63a57e98453445614fe67f28c212df7ffda43e4c5aebf6fb",
    "lean/README.md": "2668577854448fa471138b53611c1b1d390c733d1b3a92a0f2c4b4fe23c66bf2",
    "lean/LOWER.md": "47cfa2d7ecd3c5e4e9285127c9ab183a44382c0e8ade5dbe3522273e752a65e0",
    "lean/verify.py": "1577d6dd1bc52e5b8364a602abdeec99d8a94ebd36403340fe8750c87b2e9df7",
}
require(all(sha256((ROOT / p).read_bytes()).hexdigest() == h for p, h in revised.items()),
        "revised guides and short Lean driver")
require(changed == set(revised) | {"CITATION.cff", "README.md", "package.py", "paper/render.py",
                    "paper/manuscript.md", "output/pdf/binary-edit-12-5.pdf"},
        "unexpected difference from RC1")
print("PASS all 28 unchanged RC1 files match, including the full search inputs")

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


def counts(lines):
    start = "N=12 conflicting pairs=3339585"
    end = ["no 12-clique among first-0 words, so no larger first-0 class exists",
           "RESULT: no code of size 17 (all class sizes covered)"]
    require(lines.count(start) == 1 and not any("FOUND" in x for x in lines), "C graph or witness")
    require([x for x in lines if x.startswith("RESULT:")] == end[1:], "C verdict")
    rows = [x for x in lines if x.startswith("T=")]
    i = lines.index(start)
    require(len(rows) == len(EXPECTED_ROWS) and lines[i:i+7] == [start, *rows, *end],
            "C case count or order")
    result = []
    for row, (k, groups, enough, total, hits) in zip(rows, EXPECTED_ROWS):
        prefix = (f"T=17 a={k} b={17-k}: first-0 cliques={groups}  sum|Q|={total}  "
                  f"|Q|>=b:{enough}  ")
        detail, _, timing = row.rpartition("  ")
        require(detail.startswith(prefix) and re.fullmatch(
            rf"cap-feasible:\d+  completions={hits}  nodesA=[1-9]\d* nodesB=\d+  jobs=[1-9]\d*",
            detail[len(prefix):]) and re.fullmatch(r"\d+\.\ds", timing), f"C row {k}")
        result.append(detail)
    return result


original_c = (HERE / "run17.log").read_bytes()
require(sha256(original_c).hexdigest() ==
        "09e4255e69e00f53ee28a9924779e9c84c77610efe56ab74f1888c14bb40d83d",
        "original C log digest")
rerun = (HERE / "run17-1.0.1.log").read_text().splitlines()
# Only two header comments changed after the full v1.0.1 run. Restore them
# in memory to verify the complete historical file against its recorded hash.
current = (HERE / "indep12.c").read_bytes()
require(sha256(current).hexdigest() ==
        "ec28ca90ff2e87e7b1bb72b8897c23f7a5e1b4bd273645b15f6fd2779e273b7f",
        "v1.0.2 C source")
lines = current.splitlines(keepends=True)
lines[1] = b' * Written from scratch, separately from ../binary-edit (no code shared).\n'
lines[7] = b' * Reduction (different from both searches in ../binary-edit):\n'
source = sha256(b"".join(lines)).hexdigest()
require(source == "183d65e17d5dd1bf4ee60656588662989549700b95f68dc6da60e3c1e2951fc8",
        "reconstructed v1.0.1 C source")
print("PASS v1.0.2 C source and reconstruction of the v1.0.1 input")
require(len(rerun) == 18 and rerun[3:5] == [
        "Source SHA-256 " + source,
        "Build cc -O3 -pthread -DN=12 verification/indep12.c -o indep12"] and
        re.fullmatch(r"Executable SHA-256 [0-9a-f]{64}", rerun[5]) and
        rerun[6] == "./indep12 run 17 8" and rerun[14] == "Exit status 0" and
        rerun[-1] == "PASS source and executable SHA-256 unchanged", "C rerun provenance or exit")
require(counts(original_c.decode().splitlines()) == counts(rerun), "C counts changed")
print("PASS original and patched C searches agree on all four rows including nodes and jobs")
print("Compared archived records only. No new search ran.")
