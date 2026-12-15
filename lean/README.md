# Earlier kernel-only checks

This directory preserves the five proof modules from version 1.0.2. For the unrestricted theorem in version 2.0.0, see [formal/README.md](../formal/README.md) and run `sh formal/verify.sh 6` from the archive root. That proof additionally uses `native_decide`.

Run `python3 -B lean/verify.py` from the parent directory with Lean 4.31.0 available. The script builds four modules in an empty temporary directory, treats warnings as errors, checks the printed axiom lists and replays the declarations with the toolchain's `leanchecker`. No Mathlib or external Lean packages are required. See [the run log](../logs/lean.txt).

## Unconditional results

- [Lower.lean](Lower.lean) defines an edit path on lists of bits with no length restriction on intermediate words. The kernel checks the complete 16-word witness, including its equality to the text read from [code16.txt](../code16.txt). The theorem `lower_bound` gives 16 distinct length-12 words and proves that every edit path between distinct members has at least five steps. It also proves that the dynamic-programming score is the minimum number of edits, a common first bit cancels, and complementation preserves edit paths. See [the construction notes](LOWER.md).
- [Reduction.lean](Reduction.lean) proves `majority`. Any valid code of size at least 17 can be replaced by one of the same size containing at least nine zero-ending words.
- [Geometry.lean](Geometry.lean) proves equivalence of compatibility with the score threshold and disjointness of radius-two balls. It also proves reversal invariance of the score.

## One concrete upper bound

Run `python3 -B lean/verify.py --example` from the parent directory to check a fifth module, [OneLeaf.lean](OneLeaf.lean). See the [extended run log](../logs/lean-example.txt). The theorem `Edit12.Example.fixed_nine_bound` states that every valid code containing the first nine entries of [code16.txt](../code16.txt) has size at most 16. This includes **any** additional words, regardless of their first or last bit. The supplied code attains 16 with these nine words fixed.

The file enumerates all 4,096 words in 32 blocks. Each word outside the displayed pool has a checked edit alignment of cost at most four to one of the fixed nine words. The pool is covered by seven independent sets. The theorem `one_leaf` checks a single application of the coloring rule with eight words required and no remaining quota. The [experiment notes](../benchmark/README.md) describe where the colors came from. The solver and its logs are unnecessary for Lean replay.

This example proves a statement about a particular set of nine words. No argument reduces every possible code to this case.

## Conditional general upper bound

[Branch.lean](Branch.lean) gives an abstract proof system for the suffix approach. A search state has a candidate predicate P, a total requirement n, and a quota m in the designated class. A coloring with fewer than m colors on that class refutes the state when m is positive. Once m reaches zero, a coloring with fewer than n colors on all candidates suffices. Alternatively, refute both children of a vertex split. The skip child deletes the vertex. The take child restricts the candidates to its neighbors, reduces n by one, and relaxes m by at most one. This is sound even when the selected vertex is outside the designated class, since then the weakened quota only makes the child harder to refute.

The theorem `refute_sound` proves these rules by induction. The skip branches correspond to deleting earlier vertices in the paper's branch order. A proper coloring can justify rejecting what remains once all the listed branches fail. The proof system does not require a particular vertex order.

The theorem `upper_of_tree` in [Reduction.lean](Reduction.lean) proves the following implication, specialized to the actual binary edit relation.

    UpperCertificate → ∀ s : List Word, valid s → s.length ≤ 16

The premise `UpperCertificate` requires a proof of `Refute compatible endsZero (fun x => x.length = 12) 17 9`. The new [search soundness theorem](../formal/lean/Sound.lean) supplies it from checked graph data and all 256 search results. No C++ log enters the proof.

## Trust and reproduction

The script requires all reported dependencies to lie in the set `propext`, `Classical.choice`, `Quot.sound`. These are standard Lean axioms. These five modules use kernel evaluation for their finite checks. The declaration replay uses Lean's own kernel. It is an additional check within the same toolchain.

The lower bound can be checked separately with `cd lean` followed by `lean ./Lower.lean`. Use the complete directory structure so that the file inclusion can locate the witness.
