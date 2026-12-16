# Version history

## 2.0.1 · Presentation and metadata only

- Added E₂(12,5) = 16 to the subtitle and abstract, included the DOI in each footer, and clarified the proof guide, trust assumptions and provenance.
- On 16 December 2026, removed the contact invitation from page 1. The corrected PDF, release ZIP and checksums supersede the original attachments. The original Git tag is unchanged.
- The theorem, Lean sources, search programs and all original logs are unchanged from 2.0.0. All log digests are identical.

## 2.0.0 · Formal verification in Lean 4

- Proved [Edit12.binary_edit_12_5](formal/lean/Exact.lean) for every valid code, without fixing any words. Version 1.0.2 reported the same value and contained a partial formalization.
- Added a pure Lean search, a proof of its pruning and coverage rules, two finite input checks and 256 search checks. The latter 258 computations use `native_decide` and trust the native compilation chain and runtime.
- Added a reproducible build, [run evidence](formal/STATUS.md) and an explicit check of the full statement. Sections 10 to 12 of the paper describe the proof, computational assumptions and archive. Added a [source audit](formal/audit.py), [PDF comparison](paper/check_pdf.py) and an explicit opt-in for resuming a cached build.
- Retained the original construction, C and C++ search code, historical run logs and five earlier Lean modules. The numerical bound is unchanged.

## 1.0.2 · Publication edition

- Clarified the common hardware, branch orders, partition counts and scope of the Lean result. Added instructions for the separate C search to the note.
- Credited Claude for the original C implementation and run, and identified the revised driver and rerun. Updated the disclosure of other AI assistance.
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
