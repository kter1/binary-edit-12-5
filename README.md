# A sharp bound for binary length-12 codes correcting two edits

[Research note (PDF)](output/pdf/binary-edit-12-5.pdf) · [Editable manuscript](paper/manuscript.md) · [Coverage argument](method.md) · [Full Lean proof](formal/README.md) · [Cross-platform results and C search](verification/README.md) · [Solver experiments](benchmark/README.md)

**E₂(12,5) = 16.** A binary code of length 12 correcting any two insertions, deletions or substitutions can contain at most 16 words. Each edit costs one. The [16-word example](code16.txt) attains the known lower bound. The contribution here is the upper bound. Two exhaustive searches exclude a 17-word code, and any larger code would contain 17 words.

**Version 2.0.0 formally verifies both bounds in Lean 4 using `native_decide` for the upper bound.** The theorem [Edit12.binary_edit_12_5](formal/lean/Exact.lean) covers every valid code, with no fixed words. The kernel checks the construction. The upper bound uses `native_decide` for two input checks and 256 parts of the search, so it also depends on the compiler, native toolchain and runtime. See the [explicit statement](formal/checks/Claim.lean) and [verification record](formal/STATUS.md).

## Check the evidence in seconds

Run `python3 -B formal/audit.py` from the archive root. This checks the source inventory, all 256 part numbers, the assembly steps, and the recorded dependencies and timings. See [the proof record](formal/STATUS.md) for the exact scope of this check.

## Verify the full theorem

From a fresh extraction with the pinned Lean 4.31.0 toolchain, Python 3 and a POSIX shell, run

```sh
sh formal/verify.sh 6
```

The command refuses an existing formal/work directory by default. Use a clean extraction for independent verification. The six-worker [search](formal/search.log) took 7 h 58 min 46 s on the original machine. The [verification log](formal/verification.log) records assembly, the final axiom inventory and replay of 270 modules. The toolchain's replay retains the native axioms. A clean build reruns the computations. See [formal/README.md](formal/README.md) for details.

The earlier C++ programs agreed across macOS with Clang and Linux with GCC on the same Mac. A separate C implementation agreed. All three searches use the coloring argument in Lemma 2. The Lean proof addresses the theorem directly. The C and C++ implementations remain outside its scope.

## Quick checks

Run from the repository root or the extracted archive with Python 3. The first command checks the construction. The other two check the recorded results and a second witness without rerunning the searches.

```sh
python3 -B check.py 16 < code16.txt
python3 -B verification/check_logs.py
python3 -B verification/check_extra.py
```

To reproduce the exclusion of 17, run the following commands in a POSIX shell with a C++17 compiler. The two intentional abort tests are described in [the coverage argument](method.md). Budget about half an hour on hardware similar to the recorded runs.

```sh
ulimit -c 0
python3 -Bu reproduce.py --full --threads 6
```

Look for exit status zero and the final line `PASS fresh prefix and suffix searches both exclude 17`. See [Reproduction](#reproduction) for the shorter controls and the earlier kernel-only checks. The [separate C search](verification/README.md) has its own build and run commands.

## Evidence

In version 1.0.2, [the branch-order test](verification/branch_order.cpp) compares the pseudocode in Section 8 with the prefix and suffix selectors. The only changes to the three search programs since 1.0.1 are two lines in the C header comment. The [verification notes](verification/README.md) explain how to verify the source used for the original calculation.

A [full positive control](verification/prefix16.log) found 2,909 nine-word prefix groups that extend to 16. None extends with eight opposite-class words to 17. Both completion routines agreed with [direct enumeration without coloring](verification/plain.cpp) on a specified family of 5,822,777 groups. See the [supplementary controls](verification/README.md#supplementary-controls-for-section-9) for the exact inputs, limitations and commands.

The construction passes [two Python checks](check.py) using radius-two balls and a dynamic program. The [earlier Lean examples](lean/README.md) include a small kernel-only check for the first nine words of Table 1. The [full proof](formal/README.md) uses the suffix reduction. The [first search](search.cpp) groups words by their first bit. At least nine of 17 words must share a first bit. By complementing the entire code if needed, take that bit to be zero.

| Words starting with 0 | Words needed starting with 1 | Compatible first groups | First groups admitting a completion |
|---:|---:|---:|---:|
| 9 | 8 | 2,154,217,740 | 0 |
| 10 | 7 | 9,619,828 | 0 |
| 11 | 6 | 7,064 | 0 |
| 12 | 5 | 0 | 0 |

The absence of any group of 12 excludes all larger first groups. The counts are for labeled groups, without quotienting by word symmetries. The [prefix log](logs/prefix.txt) records all four counts after the workers joined.

The [second search](crosscheck.cpp) groups words by their **last** bit and constructs the graph from intersections of two-edit balls. Having selected nine zero-ending words, it seeks eight more with either ending. The [suffix log](logs/suffix.txt) also reports zero completions. Two totals agree exactly under reversal of every word.

| Cross-check | Both searches |
|---|---:|
| Compatible groups of nine | 2,154,217,740 |
| Sum of compatible opposite-group pool sizes | 71,798,616,772 |

The [audit](audit.cpp) compares both pair predicates and tests the recursive routines on positive and negative artificial examples. Of 8,386,560 unordered pairs of distinct words, both methods classify 3,339,585 as too close and 5,046,975 as compatible. The [coverage argument](method.md) explains the pruning rule, the partitions and the scope of these checks.

## Reproduction

Run the commands below inside this folder. The witness check needs only standard Python 3. The search tests assume POSIX signal handling and require a C++17 compiler with GCC or Clang built-ins and thread support. The script builds temporary executables and honors the CXX environment variable. The synthetic tests always exercise both one and six threads. The threads argument applies to the edit-code searches. The safety tests deliberately abort two child processes. On systems that save core files, disable core dumps for the test shell with `ulimit -c 0`.

```sh
# Verify the files before running them (or use sha256sum -c SHA256SUMS).
shasum -a 256 -c SHA256SUMS

# Verify the lower bound.
python3 -B check.py 16 < code16.txt

# Audit every pair, test synthetic cases, and find real size-16 witnesses.
python3 -B reproduce.py

# Run those checks plus both complete searches, sequentially.
python3 -Bu reproduce.py --full --threads 6

# Optional. Check the construction, metric lemmas and conditional reduction.
python3 -B lean/verify.py

# Include the earlier check for one fixed set of nine words.
python3 -B lean/verify.py --example
```

The harness checks archived logs first, including rejection of deliberately corrupted size-10 and size-11 counts. Only `--full` also runs the two exhaustive searches. Check for the final line **PASS fresh prefix and suffix searches both exclude 17** and exit status 0. The harness rejects witnesses, nonzero solver exits, missing summaries, differences in any of the four published prefix rows, inconsistent suffix totals and changes to the number of jobs or roots. The solvers never read reference counts. The full runs use stride 1 and offset 0. A larger stride samples jobs and cannot establish an upper bound. The original [pilot](pilot.cpp) was used for feasibility only.

## Recorded runs

Table 4 of the note compares the [macOS run](logs/release.txt) with a [Linux run](verification/linux.log) of the same two C++ programs, rebuilt with GCC 12.2.0 in a local virtual machine on the same computer. The Linux input was version 1.0.0-rc1. The C++ solver sources, reproduction harness, witness and original five Lean modules are unchanged. Both runs excluded 17 and agreed on every count in Tables 2 and 3.

A [separate C program](verification/indep12.c) on macOS reproduced the prefix group counts and found no completion. The driver checks its inputs and the number of completed jobs before reporting an exclusion. The [full v1.0.1 rerun with eight workers](verification/run17-1.0.1.log) matched the [original run](verification/run17.log) on every count, including search nodes and jobs. Use `python3 -B verification/test_indep12.py` for a short test with a C compiler. All three programs use the same coloring principle. See the [verification supplement](verification/README.md) for the reduction, provenance, controls and rerun instructions. To compare the recorded results without running any search, use `python3 -B verification/check_logs.py`.

The [extended Lean log](logs/lean-example.txt) records the five-module check including one concrete refutation. The [solver experiments](benchmark/README.md) document the unsplit 4,096-vertex graph, resource limits, four nested completion cases and certificate tests. Neither full third-party trial supplied an upper bound.

The [extended controls](logs/controls.txt) add 28 comparisons against a plain Python clique enumerator and two checks of the size-12 prefix abort. Run just these with `python3 -B test_graphs.py`. The artificial graphs are available only in dedicated test builds. The normal edit-code binaries do not load graph files.

The [review run](logs/review.txt) uses the expanded harness, including distance histograms, malformed-summary tests and both complete searches. It exited successfully on 14 December 2026 with prefix and suffix search times of 724.09 and 665.96 seconds. The [Lean log](logs/lean.txt) records the separate formal checks. The Python and C++ verification does not need Lean. The optional Lean run requires the pinned toolchain and its bundled `leanchecker`.

The [full reproduction log](logs/reproduction.txt) records a clean rebuild and sequential run on 13–14 December 2026 using Apple Clang 16, C++17 and six threads per search. The script exited with status 0. The two search phases took 617.82 and 634.74 seconds, excluding graph construction. The counts agree with the original parallel runs.

The individual prefix and suffix logs come from the first runs. After each solver wrote its completion summary, the surrounding shell attempted to assign a read-only variable and returned an error. The reproduction script bypassed that wrapper and checked each executable's exit status directly.

## Context and scope

[Sheridan Houghten's binary table](https://www.cosc.brocku.ca/~shoughten/binaryedit.html) dates the lower bound 16 to August 2005 and the upper bound 18 to August 2006. [Abraham Yeung's fixed-length table](https://abrahamyeung.com/edit-codes/) retained 16–18 in the version updated 5 December 2026. That entry derives from Houghten's table. Relative to those tables, the contribution here is the upper bound.

The [OEIS source for A230381](https://github.com/oeis/oeisdata/blob/main/seq/A230/A230381.seq) lists the corresponding sequence through length 11. [Wang’s ternary study](https://github.com/XiaTiaoQAQ/ternary-edit-code-6-3-lean/tree/v1.0.0) uses related prefix and completion searches for a different alphabet and distance. A literature and repository search on 14 December 2026 found no earlier determination of this exact case. Unindexed or unpublished results may exist.

**AI assistance.** The author selected the problem and requested tests and critical review. ChatGPT and Codex assisted with algorithms, testing and writing. Codex implemented the Lean search, developed the proof and ran the checks. Claude wrote the separate C verifier and ran its original full search. Codex revised the driver and repeated that search. DeepSeek, Gemini and Muse provided feedback. All runs were internal to this project. Outside replication and priority remain unconfirmed.

## Citation and reuse

[Version DOI](https://doi.org/10.5281/zenodo.25242112) · [GitHub release v2.0.0](https://github.com/kter1/binary-edit-12-5/releases/tag/v2.0.0)

[All versions](https://doi.org/10.5281/zenodo.25214975) · [Earlier publication v1.0.2](https://doi.org/10.5281/zenodo.25214976)

kter1 (2026). *A sharp bound for binary length-12 codes correcting two edits*. Research note and verification software, version 2.0.0. See [CITATION.cff](CITATION.cff) and the [version history](CHANGELOG.md).

The software and Lean files use the MIT license. The note and original documentation and evidence use CC BY 4.0. See [license scope and texts](LICENSE.md).

## Rebuild the archive

Run `python3 -B package.py ../copy.zip` with a new destination. The [packaging script](package.py) uses an explicit file list and regenerates the internal checksums. It packages existing results without rerunning them. The checksums identify the files. They cannot establish mathematical correctness or priority.

## Editing the manuscript

The manuscript is plain Markdown. The nine blocks separated by horizontal rules correspond to the nine PDF pages. To typeset it, run `python3 paper/render.py` in a Python environment with ReportLab (tested with 4.4.9). The renderer uses the Georgia, Arial, Arial Unicode and Courier New TrueType families in the macOS supplemental fonts directory. Set `PAPER_FONTS` to a folder with the same font files on another machine. The paper is optional for running the verification code. Run `python3 -B paper/check_pdf.py` with pypdf 6.21.4 to compare the PDF with the Lean declarations, witness files and log digests. The [checker](paper/check_pdf.py) verifies text and links. Inspect the rendered pages for layout as well.
