"""Short regression tests for the separate C search. No length-12 exclusion."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

SOURCE = Path(__file__).with_name("indep12.c")


def build(work, source):
    binary = work / "verifier"
    subprocess.run([os.getenv("CC", "cc"), "-O2", "-pthread", "-DN=8",
                    str(source), "-o", str(binary)], check=True)
    return binary


def run(binary, args, data="", *, status=0, expected=""):
    result = subprocess.run([str(binary), *args.split()], input=data, text=True,
                            capture_output=True, timeout=30)
    if result.returncode != status or expected not in result.stdout:
        raise SystemExit(f"Unexpected outcome for {args!r}: {result}")
    if status == 2 and (not result.stderr.strip() or
                        any(s in result.stdout for s in ("RESULT:", "FOUND", "cliques=", "completions="))):
        raise SystemExit(f"Expected a diagnostic without a verdict for {args!r}")
    return result


def main():
    with TemporaryDirectory() as folder:
        work = Path(folder)
        binary = build(work, SOURCE)
        for args in ("run 4 0", "run 4 none", "run 4 -1", "run 4 65", "run 4 2x",
                     "run 4 1 3 2", "run 4 1 1", "run 0 1", "run 257 1", "complete -1"):
            run(binary, args, status=2)
        for mode in ("check", "complete 4"):
            for data in ("", "0000000\n", "000000000\n", "0000x0000\n", "00000000\n" * 257):
                run(binary, mode, data, status=2)
        print("PASS rejected 10 invalid command lines and 10 malformed files")

        words = "01111111\n00011000\n11100100\n10000011\n"
        for data in (words, words.rstrip(), words.replace("\n", "\r\n")):
            run(binary, "check", data, expected="4 words, minimum distance 5, pairs below 5: 0")
        run(binary, "complete 4", words, expected="T=4: completions=1")
        run(binary, "run 5 1 4 4", expected="not a full proof")
        for workers in (1, 8):
            run(binary, f"run 4 {workers}", expected="RESULT: a code of size 4 exists")
            run(binary, f"run 5 {workers}", expected="RESULT: no code of size 5 (all class sizes covered)")
        print("PASS length-8 inputs, fixed class, partial range and both decisions with 1 and 8 workers")

        # Omit exactly one job in a disposable build. The driver must withhold its result.
        source = SOURCE.read_text()
        marker = "if (j >= njobs) break;"
        if source.count(marker) != 1:
            raise SystemExit("Cannot locate the job loop")
        altered = work / "missing_job.c"
        altered.write_text(source.replace(marker, marker + "\n        if (j == 0) continue;"))
        test = build(work, altered)
        for workers in (1, 8):
            result = run(test, f"run 5 {workers}", status=2)
            if result.stderr.strip() != "incomplete search":
                raise SystemExit("The missing job did not trigger the completion check")
        print("PASS one omitted job prevented a verdict with 1 and 8 workers")


if __name__ == "__main__":
    main()
