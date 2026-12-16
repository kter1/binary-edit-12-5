# E₂(12,5) = 16

**Among any 17 distinct 12-bit words, two are at most four edits apart.** With 16 words, every pair can be at least five edits apart.

Five is the minimum Levenshtein distance needed to correct any combination of up to two insertions, deletions or substitutions. Each edit costs one.

[Houghten’s table](https://www.cosc.brocku.ca/~shoughten/binaryedit.html) gave bounds of 16 to 18. A [16-word code](code16.txt) attains the lower bound. [Version 1.0.2](https://doi.org/10.5281/zenodo.25214976) ruled out 17 by exhaustive search. [Version 2.0.0](https://doi.org/10.5281/zenodo.25242112) added the Lean proof. **Version 2.0.1 updates presentation and metadata only.**

[Paper](https://github.com/kter1/binary-edit-12-5/blob/v2.0.1/output/pdf/binary-edit-12-5.pdf) · [Theorem](https://github.com/kter1/binary-edit-12-5/blob/v2.0.1/formal/checks/Claim.lean) · [Source and data](https://github.com/kter1/binary-edit-12-5/releases/tag/v2.0.1)

## Why 17 is impossible

Among 17 words, at least nine end in the same bit. Flipping every bit preserves distance, so we can take that bit to be zero. The search considers compatible groups of nine and looks for eight more words **with either ending**. No group succeeds. Any larger code would contain a set of 17.

The Lean kernel checks the construction. The [upper bound](https://github.com/kter1/binary-edit-12-5/blob/v2.0.1/formal/README.md) uses `native_decide` for two input checks and 256 search computations. These rely on the compiler, native toolchain and runtime. Replay retains those results as axioms.

## Check the result

From a fresh extraction of the release ZIP, run the following with Python 3.

```sh
python3 -B check.py 16 < code16.txt   # Check all 120 pairs
python3 -B formal/audit.py           # Inspect sources and logs only
```

To recompute the full theorem with Lean 4.31.0, Python 3 and a POSIX shell, run `sh formal/verify.sh 6`. The original six-worker search took about eight hours.

[Proof record](formal/STATUS.md) · [C and C++ checks](verification/README.md) · [Third-party solver trials](benchmark/README.md) · [Licenses](LICENSE.md)

The project reproduced the result in Lean, C and C++ on [Linux x86-64](https://github.com/kter1/binary-edit-12-5/blob/main/verification/linux-run.txt). Send replication reports or discrepancies via [GitHub Issues](https://github.com/kter1/binary-edit-12-5/issues).

Cite this edition as [version 2.0.1, DOI 10.5281/zenodo.25265755](https://doi.org/10.5281/zenodo.25265755). The [concept DOI](https://doi.org/10.5281/zenodo.25214975) identifies all versions.

This [AI-assisted work](https://github.com/kter1/binary-edit-12-5/blob/v2.0.1/paper/manuscript.md#12-archive-and-provenance) awaits independent replication. Historical priority remains unconfirmed.
