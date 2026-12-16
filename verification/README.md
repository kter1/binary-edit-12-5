# Evidence for the upper bound

Section 8 and Table 4 compare the two C++ searches across operating systems. The third search uses a separate C implementation. All runs were conducted within this project. They share the coloring argument of Lemma 2. The [separate Lean proof](../formal/README.md) verifies the unrestricted theorem using `native_decide`. External replication remains unconfirmed.

**First runs.** After each of the original [prefix](../logs/prefix.txt) and [suffix](../logs/suffix.txt) searches printed its final counts, the shell wrapper failed while assigning a read-only variable. A [clean rerun](../logs/reproduction.txt) bypassed the wrapper. Both solvers exited successfully and reproduced those counts.

## Linux x86-64 rerun

On 15–16 December 2026 (UTC), the project reran [v2.0.0](https://github.com/kter1/binary-edit-12-5/tree/2fc7e075e3fb403025940d7f5a73736f32a5ffd2) on Ubuntu 24.04 x86-64 using GitHub Actions. This used different hardware from the original Mac. All 20 jobs passed.

The [run record](linux-run.txt) preserves the tested commit, selected log excerpts, counts and artifact hashes. The [timing table](linux-parts.tsv) lists all 256 Lean search parts. Both files are included here so readers can inspect the evidence after the [original job logs](https://github.com/kter1/binary-edit-12-5/actions/runs/49671544039) expire.

| Check | Result |
| --- | --- |
| C++ prefix and suffix searches | Each counted 2,154,217,740 nine-word groups and a total pool size of 71,798,616,772. Neither found a 17-word code. |
| Separate C search | All counts for class sizes 9 through 12 matched the [archived C run](run17-1.0.1.log). No class yielded a completion. |
| [Lean proof](../formal/STATUS.md#linux-x86-64-rerun) | Lean recomputed both input checks and all 256 search parts. All passed. |

The C and C++ jobs used GCC 13.3.0 and four threads per search. The [workflow](https://github.com/kter1/binary-edit-12-5/blob/ca738e7df9a7c4e391ee9f493ea518f05e0409d2/.github/workflows/linux-x64.yml) records the build commands and the checks against the archived counts.

## Original Mac and Linux VM inputs

The [macOS log](../logs/release.txt) records Apple Clang 16 on arm64. The [Linux log](linux.log) records GCC 12.2.0 and Python 3.12.16 in a Debian 12 container on an arm64 Linux VM on the same Mac. Each search used six threads. Search times in Table 4 exclude graph construction. The Linux harness took 1,781 seconds including compilation and controls.

The Linux rerun used the unmodified archive `binary-edit-12-5-1.0.0-rc1.zip`, SHA-256 `8768e8a8d02833ef3d7bd5696134198ce8a45733d9a624c1599c1909a13ecb77`. The transcript records the archive digest, all 39 file checks before execution and a final integrity check. The [original manifest](rc1-SHA256SUMS) allows comparison with this version. Of those 39 files, 28 remain identical. The 11 revisions cover the documentation, citation, packaging script, manuscript, PDF, renderer and short Lean driver. The [log checker](check_logs.py) tests the exact list of differences and checks the five revised guide and driver hashes introduced in version 2.0.0. The C program ran separately on macOS.

## Compare the logs or rerun the searches

Run these commands from the top of the extracted archive. The first two check existing files and summaries only. The final command rebuilds both C++ programs and repeats the full computation on a machine with GNU g++.

```sh
sha256sum -c SHA256SUMS   # On macOS use shasum -a 256 -c SHA256SUMS
python3 -B verification/check_logs.py
ulimit -c 0
CXX=g++ python3 -Bu reproduce.py --full --threads 6
```

Require a successful exit and the line `PASS fresh prefix and suffix searches both exclude 17`. The fresh section starts at `Starting fresh exhaustive runs`. Both passes must use stride 1 and offset 0. The prefix search has 404,987 jobs, the suffix search 1,487 roots. Their nine-word totals agree under reversal. The four prefix rows are below. The pool in each row consists of words starting with 1 compatible with the chosen group.

| Group size | Groups | Pools large enough | Sum of pool sizes | Groups with a completion |
|---:|---:|---:|---:|---:|
| 9 | 2,154,217,740 | 2,133,880,827 | 71,798,616,772 | 0 |
| 10 | 9,619,828 | 8,524,536 | 159,214,011 | 0 |
| 11 | 7,064 | 4,137 | 55,404 | 0 |
| 12 | 0 | 0 | 0 | 0 |

## Separate search in C

Claude wrote the separate C implementation and ran the [original search](run17.log) using the source at commit `acc6cf4eabfecefb2246b205f3db60131370b8b5` (source SHA-256 `fca7a2d34331d78131129b8fcb2f4f65971441231be6e84d13989b48a61a9513`). That driver could report an exclusion if given zero workers. The recorded run used eight workers and visited search nodes at every class size.

Codex revised the driver and repeated the full search. The [revised program](indep12.c) rejects invalid numbers and malformed word files, checks thread setup and joins, and requires the number of completed jobs to match the number scheduled for each class size. The search recurrences and coloring rules are unchanged. The [v1.0.1 full run](run17-1.0.1.log) used Apple Clang 16 on macOS with eight workers and exited successfully after 2,306.40 seconds of wall time. All four rows agree with the original on every count, including search nodes and jobs. The log records the source and executable hashes and the exit status. The executable hash identifies this local build and may vary across builds.

The [short regression test](test_indep12.py) compiles temporary length-8 builds. It checks both search outcomes, invalid inputs and partial ranges. A disposable build skips one job and must withhold its verdict with both one and eight workers. Run `python3 -B verification/test_indep12.py` with a POSIX C compiler. Set `CC` to select the compiler.

Version 1.0.2 updates only lines 2 and 8 of the C header comment. The [log checker](check_logs.py) verifies the current source hash, restores those two historical lines in memory, then checks the reconstructed file against the source hash in the v1.0.1 log. The exact source is also available in Git at commit `bc0a60ae7c444757f0a8aacf7cc976acf2fa219a`. On the original Mac, rebuilding both files with the recorded command gave identical preprocessed sources and identical executables matching the logged executable hash. All original transcripts remain unchanged.

The C program compiles without the C++ sources. The program accepts word lengths 7 through 12 at compile time and 1 through 64 workers. For `check` and `complete`, supply one binary word per line with exactly the compiled word length. A final newline is optional.

For a hypothetical 17-word code, take the largest size *a* among the two first-bit classes and the two last-bit classes. These four classes overlap. Reversal and complementation preserve distance and permute the classes, so a class attaining *a* can be placed first-bit 0. Then *a* is at least nine and neither last-bit class can exceed *a*. The program tries each *a* separately, choosing *a* mutually compatible words starting with 0 and seeking 17 − *a* further words starting with 1. It stops when there is no group at all of size 12.

The counts of groups, pool sizes and sufficiently large pools precede the last-bit constraints. They agree directly with the table. The C program then applies the limits on the last-bit counts. If the remaining allowances are *c₀* and *c₁* and the pool contains *p₀* and *p₁* words of each ending, it can supply at most min(*c₀*, *p₀*) + min(*c₁*, *p₁*) words. The C completion count tests the restricted problem. Its zero total suffices because every hypothetical code has a normalized representative satisfying the limits.

```sh
work=$(mktemp -d)
cc -O3 -pthread -DN=12 verification/indep12.c -o "$work/indep12"
"$work/indep12" selftest
"$work/indep12" check < code16.txt
"$work/indep12" complete 16 < code16.txt
"$work/indep12" complete 17 < code16.txt
"$work/indep12" run 17 8
```

The controls should report zero distance-identity failures, minimum distance five and a completion for 16 only. The two `complete` commands fix the entire first-bit-0 class and impose the last-bit limits. The [Lean case](../lean/README.md) instead allows arbitrary additional words. For the full C search, require exit status zero, all four rows, absence of any witness, and the final line `RESULT: no code of size 17 (all class sizes covered)`. The program can also exit normally on a positive result. Compare the counts with the two logs. Timing differences are expected.

## Checking the branch order in Section 8

The [branch-order test](branch_order.cpp) builds a list-based reference implementation and compares it with the production prefix selector and suffix color-removal routine followed by their respective iteration orders. It checks 1,152 lists per solver on synthetic inputs. Some lists must distinguish the orders. The exact number of differences may vary with the standard library’s shuffle implementation.

```sh
work=$(mktemp -d)
c++ -O2 -std=c++17 -pthread verification/branch_order.cpp -o "$work/order"
"$work/order"
```

This checks ordering only. The separate [partition reconstruction](partitions.py) uses the real 11-bit distance graph.

## Supplementary controls for Section 9

The [size-16 log](prefix16.log) records a six-thread run on the same Apple M2. Omitting the `all` argument makes the unchanged prefix solver test exactly nine starting-zero words with seven starting-one words. All 404,987 jobs ran. Of 2,154,217,740 groups, 2,142,012,697 had at least seven candidates and **2,909** admitted a compatible seven-set. The sum of pool sizes is 71,798,616,772. Each successful group counts once.

The [first code printed](prefix16-witness.txt) can vary with thread scheduling. Table 1 reproduces the [earlier pilot witness](../code16.txt) from the sampled search `pilot 9 16 4 100 73`, which used a different job order. Both examples attain the known lower bound.

The [extra log](controls.log) combines standard output from the four tests below. The C++ graph builder writes its conflict count to standard error. To check these records and the witness, run `python3 -B verification/check_extra.py`. To regenerate results, use Python 3.10 or later, a C++17 compiler and a POSIX shell in the extracted archive root.

```sh
set -eu
ulimit -c 0
work=$(mktemp -d)
c++ -O3 -std=c++17 -pthread search.cpp -o "$work/search"
"$work/search" 9 16 6 1 0 > "$work/code.txt" 2> "$work/counts.txt"
python3 -B check.py 16 < "$work/code.txt"
cat "$work/counts.txt"
c++ -O3 -std=c++17 -pthread verification/plain.cpp -o "$work/plain"
python3 -B verification/short.py > "$work/controls.log"
python3 -B verification/partitions.py >> "$work/controls.log"
"$work/plain" >> "$work/controls.log"
python3 -B verification/test_pruning.py >> "$work/controls.log"
diff -u verification/controls.log "$work/controls.log"
```

- [Short lengths](short.py) builds each graph at lengths 8, 9 and 10 by dynamic programming. It checks cliques in increasing vertex order, pruning only by the number of remaining vertices.
- [Partition counts](partitions.py) uses every pair of 11-bit words to reconstruct both orders and count the first and second choices. It checks task creation. It cannot observe the execution of individual tasks in past runs.
- [Direct comparison](plain.cpp) fixes the initial two Table 1 words. It enumerates all 5,822,777 nine-sets containing them in the zero-prefix class by taking the remaining seven in increasing order. It uses the original distance function and checks every reversed adjacency against the separately built suffix graph. Each group gives the actual prefix completion routine an opposite-class pool. The suffix routine receives the full common neighborhood after reversal, including both endings, independently of the deletions along a suffix branch.
- For each pool a direct recursion tries increasing sequences until it finds the requested size or exhausts the candidates. Both solver answers are checked individually at sizes seven and eight. The 23,291,108 answers agreed. For each choice of pool, 47 groups admit seven extra words and none admits eight. The test covers one specified family. The remaining groups still rely on the exhaustive programs.
- [Fault test](test_pruning.py) checks the original routines on the first nine Table 1 words, then compiles two temporary variants. Each sets aside one extra color in one routine. Both must fail on the known positive input at the expected routine. The altered copies are never used for a reported search.

## Prior work

A [search of the literature and public repositories](https://github.com/kter1/binary-edit-12-5/blob/v2.0.0/README.md#context-and-scope) on 14 December 2026 found no earlier determination of E₂(12,5) in the sources checked. Unpublished or unindexed results may exist. Historical priority remains unconfirmed.
