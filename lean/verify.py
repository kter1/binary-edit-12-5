"""Build and replay the core modules and optionally one specific completion case."""
import argparse
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
MODULES = {
    "Lower": ["lower_bound", "code16_txt", "path_score", "common_prefix", "path_complement_iff"],
    "Branch": ["refute_sound"],
    "Reduction": ["majority", "upper_of_tree"],
    "Geometry": ["compatible_iff_disjoint", "compatible_iff_score", "score_reverse"],
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--example', action='store_true',
                        help='also check the concrete fixed-nine example')
    args = parser.parse_args()
    modules = dict(MODULES)
    if args.example:
        modules["OneLeaf"] = ["Example." + n for n in
                              ("one_leaf", "at_most_seven", "fixed_nine_bound")]
    version = subprocess.check_output(["lean", "--version"], cwd=HERE, text=True)
    print(version.strip(), flush=True)
    pinned = (HERE / "lean-toolchain").read_text().strip().split(":v")[-1]
    if "version " + pinned + "," not in version:
        raise SystemExit("Use the pinned Lean release " + pinned)
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=HERE, text=True).strip()
    checker = Path(prefix) / "bin" / "leanchecker"
    with TemporaryDirectory() as d:
        env = dict(os.environ, LEAN_PATH=d)
        for module, expected in modules.items():
            proc = subprocess.run(
                ["lean", "-j1", "-DwarningAsError=true", "-o", str(Path(d)/(module+".olean")),
                 "./"+module+".lean"], text=True, stdout=subprocess.PIPE, cwd=HERE, env=env)
            print(proc.stdout, end="", flush=True)
            proc.check_returncode()
            for name in expected:
                match = re.search(r"'Edit12\." + re.escape(name) + r"' depends on axioms:\s*\[([^]]*)\]",
                                  proc.stdout)
                if not match or not set(re.findall(r"[\w.]+", match[1])) <= ALLOWED:
                    raise SystemExit("Missing or unexpected axiom report for " + name)
        subprocess.run([str(checker), "-v", *modules], cwd=HERE, env=env, check=True)
    print("PASS construction, metric lemmas, majority and conditional pruning proof")
    if args.example:
        print("PASS one concrete upper bound for codes containing Table 1's first nine words")
    print("For the complete theorem using native_decide run sh formal/verify.sh 6 from the archive root.")


if __name__ == "__main__":
    main()
