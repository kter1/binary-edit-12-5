# Binary edit codes of length 12 in Lean 4

This directory contains the unrestricted Lean 4 proof of the theorem first reported in [version 1.0.2](https://doi.org/10.5281/zenodo.25214976). See the [verification record](STATUS.md) for the completed run and the [paper](../paper/manuscript.md) for the mathematical argument.

## Statement

[Exact.lean](lean/Exact.lean) proves the following statement with no hypotheses.

```lean
theorem binary_edit_12_5 :
    (∃ s : List Word, valid s ∧ s.length = 16) ∧
      ∀ s : List Word, valid s → s.length ≤ 16
```

[Lower.lean](lean/Lower.lean) defines a word as a list of Booleans. Its path relation counts single insertions, deletions and substitutions at arbitrary positions, with no restriction on intermediate lengths. [Reduction.lean](lean/Reduction.lean) defines validity as distinct length-12 words such that every path between two different words costs at least five. The theorem concerns arbitrary valid codes. Neither a prescribed subset nor a restriction to a 9+8 split appears in the conclusion.

## Fast inspection

Run `python3 -B audit.py` from this directory. The scanner checks all 270 module sources plus [Claim.lean](checks/Claim.lean) for the literal identifiers `implemented_by`, `extern`, `unsafe`, `sorry`, `sorryAx`, `admit`, `run_tac` and simple axiom declarations. It checks the two input calls and all 256 numbered search calls to `native_decide` and their assembly. It also checks the recorded axiom names and summarizes the search log. This is a textual check of this project. It cannot rule out changes introduced by macros or the behavior of Lean, its libraries, compiler, linker or runtime.

Use `python3 -B audit.py --source-only` to omit the log checks. This is the mode run by [verify.sh](verify.sh), so the recorded results are unnecessary for the proof.

## Reproduce

Use a clean extraction with no `work/` directory. Install the pinned Lean 4.31.0 toolchain with its C compiler and leanchecker, a POSIX shell and Python 3. Run from this directory.

```sh
sh verify.sh 4 > rerun.log 2>&1
```

The argument chooses 1 to 8 workers. Allow several hours. A command failure gives a nonzero exit status. The release ZIP contains sources, inputs and logs, with no compiled objects. The default command stops if work/ already exists. From a fresh extraction each result is computed again. No external solver or Mathlib installation is required.

For an interruption on a trusted working copy, stop the previous workers and explicitly run `sh verify.sh 4 --resume`. This allows the driver to reuse the matching local engine build and part objects. Each reused part has a recorded input fingerprint, generated-source hash and object hash. The fingerprint covers the Lean version, Engine.lean, Jobs.lean, bans.txt and the compile script. It does not authenticate the cache or include every toolchain binary. Resume is for continuation on a trusted machine. Use a new extraction for independent verification.

[run.py](run.py) generates tiny Lean modules with literal residue numbers. [compile](compile) and [table](table) use the pinned toolchain to compile the Lean definitions into local shared libraries for fast evaluation. [assemble.py](assemble.py) generates [AllChunks.lean](lean/AllChunks.lean), builds the final theorem, checks its axiom inventory, checks the explicit [statement](checks/Claim.lean) and calls the toolchain's leanchecker. The data files supply the proposed vertex order and conflict masks. All inputs are included.

For an additional replay of the final theorem with its imports in a fresh environment, run the following after the build succeeds.

```sh
cd lean
LEAN_PATH="$PWD/../work" "$(lean --print-prefix)/bin/leanchecker" --fresh -v Exact
```

## Optional macOS spot check

Run `sh sample_macos.sh` from this directory with the Apple command line tools and the pinned Lean toolchain. The [script](sample_macos.sh) creates a new work-sample/ directory, compiles the generated C for Engine and Jobs with /usr/bin/clang at -O2 and links with leanc. It evaluates parts 000, 128 and 255 concurrently. The main build uses leanc at -O3. The [sample log](sample_macos.log) records this separate test. Do not add this directory to the release. The sample cannot replace the full run. It shares the host, Lean code generator, runtime and linker with that run.

## What Lean checks

1. [Lower.lean](lean/Lower.lean) checks the 16-word list against code16.txt and its pairwise distances with kernel computation. [Geometry.lean](lean/Geometry.lean) connects the path relation to radius-two edit balls. [Reduction.lean](lean/Reduction.lean) uses complementation to give any hypothetical code of at least 17 words a representative with at least nine zero-ending words.
2. The two files in data/ are untrusted inputs derived from the suffix solver's ordering and conflicts. [Validate.lean](lean/Validate.lean) enumerates all length-12 words and builds a second conflict relation from short edit paths. Its sentinel encoding distinguishes different lengths. [Evidence.lean](lean/Evidence.lean) proves that the checked rows preserve every compatible pair and only place incompatible words together in a color. [NativeTable.lean](lean/NativeTable.lean) evaluates both finite checks.
3. [Engine.lean](lean/Engine.lean) implements a pure Lean bitset search. [Sound.lean](lean/Sound.lean) proves the coloring and branch rules generate a refutation in the sense of [Branch.lean](lean/Branch.lean). Chosen and skipped vertices both have to be accounted for. When the quota reaches zero the entire remaining pool is eligible, including further zero-ending words. Running out of branching fuel with an unresolved mask makes the check fail.
4. [Jobs.lean](lean/Jobs.lean) partitions the root pivots by rank modulo 256. Each part traverses all previous skips. The combine theorem proves the parts cover the unsplit search. [Assemble.lean](lean/Assemble.lean) requires a proof for every index. No numerical count, log or digest is a mathematical premise.
5. [Controls.lean](lean/Controls.lean) tests a compatible pair, a blocked pair, positive and negative sizes, multiple quotas and exhausted fuel. These small examples use kernel evaluation.

## Trust boundary

The lower bound and general soundness arguments use only standard Lean axioms. The full verification uses `native_decide` for two input checks and 256 search checks. On the pinned toolchain, these introduce 258 compiler-generated axioms. This means the computation also trusts the Lean compiler, its native compilation chain and the runtime. See [the complete final axiom list](verification.log), lines 289 through 549, for every dependency name. The final axiom audit expects only those evaluations and the standard axioms propext, Classical.choice and Quot.sound. The leanchecker replay checks proof terms while retaining those axioms. Rebuilding from fresh source reruns the computations. This method does not provide a kernel-only proof of the upper bound.
