# Lean 4 proof with compiler-assisted computation

The theorem [Edit12.binary_edit_12_5](lean/Exact.lean) establishes the existence of a 16-word code and the universal upper bound 16. The upper bound applies to every list of distinct binary words of length 12 satisfying the edit-distance condition. [Claim.lean](checks/Claim.lean) applies the theorem to an explicit spelling of these conditions.

## Linux x86-64 rerun

The project repeated the full proof on Ubuntu 24.04 with Lean 4.31.0. Each job in the [workflow](https://github.com/kter1/binary-edit-12-5/blob/ca738e7df9a7c4e391ee9f493ea518f05e0409d2/.github/workflows/linux-x64.yml) checked out [v2.0.0](https://github.com/kter1/binary-edit-12-5/tree/2fc7e075e3fb403025940d7f5a73736f32a5ffd2) and verified the 350 checksums in that release.

Sixteen groups of workers recomputed all 256 search parts from scratch. The original timings only determined how the work was divided. The [timing table](../verification/linux-parts.tsv) lists each part, elapsed seconds, group and GitHub job ID.

The [run record](../verification/linux-run.txt) includes the assembly results. The assembly job checked the new modules’ fingerprints, repeated both input checks, verified the explicit theorem statement and replayed 270 modules. Replay retains the 258 native results as axioms.

The [C and C++ searches](../verification/README.md#linux-x86-64-rerun) also reproduced the bound. All 20 jobs passed. Independent replication by another group remains open.

## Computational environment

The original job ran on one Apple M2 Mac with 16 GiB of installed RAM. At the time of the follow-up checks the host reported macOS 26.6.2 and the pinned Lean 4.31.0 toolchain reported Clang 22.1.4 through leanc. The build scripts compile generated C at -O3. No peak resident memory measurement is available for the full search.

The [search loop](lean/Engine.lean) and [partition loop](lean/Jobs.lean) have 4,096 iterations of fuel per invocation. The limit of 2,048 steps per independent set can leave more vertices to branch on. Exhausted branching fuel returns success only for an empty mask. A check with zero remaining vertices required returns false because the target has already been met.

## Additional local check

A separate build regenerated the C output for Engine and Jobs from the same Lean sources. The generated C matched byte for byte. Apple Clang 16 at -O2 compiled these two modules, and leanc linked them. The first, middle and last part numbers 000, 128 and 255 were evaluated again in a fresh directory. All three passed. See the [output](sample_macos.log) and [reproduction script](sample_macos.sh). The same Mac, Lean compiler and runtime were used, so independent replication remains open.

## Evidence

- The six-worker [search](search.log) ran from December 14, 2026 at 18:31:56 through December 15 at 02:30:42 Eastern time, a wall time of 7 h 58 min 46 s. All 256 parts passed. Several simultaneous worker messages overlap in this original log. Every numbered result is present. The shortest, median and longest part times were 141.7, 548.7 and 3,535.4 seconds. They overlap because the workers ran concurrently.
- [Verification](verification.log) reused the completed search modules after validating their fingerprints, recomputed both input checks, assembled the complete theorem, inspected the final axioms and replayed all 270 modules. The native computations remain axioms during this replay. For an independent rerun, extract into a new directory and run the command in the [README](README.md).
- An additional replay of Exact and its imports with the pinned leanchecker in a fresh environment succeeded. This also retains the native computation axioms.
- The [full list of dependency names](verification.log) appears at lines 289 through 549. The final dependency list comprises propext, Classical.choice, Quot.sound and exactly 258 native_decide declarations. No admitted proof or user-defined axiom occurs in the theorem. The unrestricted upper bound is compiler-dependent.
- Lower.lean, Branch.lean, Reduction.lean, Geometry.lean and code16.txt match the published version 1.0.2. Version 2.0.0 supplies the large computation described as missing in the earlier Reduction.lean. The original publication contains a partial formalization.
