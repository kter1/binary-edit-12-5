# Version history

## 1.0.0 · Research note and verification package

- Added a complete 9 + 7 comparison run and its witness, uncolored completion checks for a specified family of real inputs, deliberate pruning defects in temporary copies, smaller exact cases and a separate reconstruction of task counts.
- Documented vertex orders, work assignment, the size-12 abort, positive tests, proof boundaries and log digests. Added file-specific license terms.
- The three search implementations, the original witness, Lean development and archived size-17 results are unchanged from 1.0.0-rc2.

## 1.0.0-rc2 · Private review version

Added a Linux/GCC reproduction of the two C++ searches and a separate C search on macOS. The Linux guest ran on the same physical computer. The C++ solver, test and proof inputs were unchanged from 1.0.0-rc1.

## 1.0.0-rc1 · Private review version

Packaged the two C++ searches, macOS logs, construction, controls, formal lemmas, fixed-nine certificate and third-party solver experiments. The [input manifest](verification/rc1-SHA256SUMS) identifies the files used for the Linux rerun.
