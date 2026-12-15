# Version history

## Unreleased

- Reworded the AI disclosure in the note and documentation. The results, code, proofs and logs are unchanged from the archived version 1.0.2.

## 1.0.2 · Publication edition

- Clarified the common hardware, branch orders, partition counts and scope of the Lean result. Added instructions for the separate C search to the note.
- Credited the AI assistant that wrote and ran the original C implementation, and identified the revised driver and rerun. Updated the disclosure of other AI assistance.
- Replaced two obsolete folder references in the C header comment. The compiled verifier matched the executable hash in the v1.0.1 full-run log on the original machine. The C++ programs, Lean files, construction and all earlier logs are unchanged.
- Added a [branch-order comparison](verification/branch_order.cpp) and a check that recovers the exact v1.0.1 C file in memory before checking its recorded digest.

## 1.0.1 · Verification safeguards and full C rerun

- Fixed a false exclusion when the supplementary C verifier started no workers. It now requires 1–64 workers and checks thread setup, joins and the number of completed jobs.
- Bounded numeric arguments, input lengths and word counts. Malformed files now cause an error. Added [short regression tests](verification/test_indep12.py), including an omitted job in a disposable build.
- Repeated the complete size-17 C search with eight workers. All four rows match the original counts. The [comparison script](verification/check_logs.py) checks both records and the source digest for the new run.
- The two C++ solvers, Lean sources, construction and original logs are unchanged. The note and citation now identify this revision.

## 1.0.0 · Research note and verification package

- Added a complete 9 + 7 comparison run and its witness, uncolored completion checks for a specified family of real inputs, deliberate pruning defects in temporary copies, smaller exact cases and a separate reconstruction of task counts.
- Documented vertex orders, work assignment, the size-12 abort, positive tests, proof boundaries and log digests. Added file-specific license terms.
- The three search implementations, the original witness, Lean development and archived size-17 results are unchanged from 1.0.0-rc2.

## 1.0.0-rc2 · Private review version

Added a Linux/GCC reproduction of the two C++ searches and a separate C search on macOS. The Linux guest ran on the same physical computer. The C++ solver, test and proof inputs were unchanged from 1.0.0-rc1.

## 1.0.0-rc1 · Private review version

Packaged the two C++ searches, macOS logs, construction, controls, formal lemmas, fixed-nine certificate and third-party solver experiments. The [input manifest](verification/rc1-SHA256SUMS) identifies the files used for the Linux rerun.
