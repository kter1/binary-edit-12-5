# Formal check of the construction

With Lean 4.31.0 installed, run the following command from this directory.

```sh
lean ./Lower.lean
```

Keep the `./` prefix. Lean needs a parent directory for `include_str`, which reads [the construction](../code16.txt). No third-party library is needed. The code uses the Lean standard library. Each printed axiom list should be a subset of `propext` and `Quot.sound` on the pinned toolchain.

The statement `Edit12.lower_bound` supplies a list of 16 distinct words of length 12 over `Bool`. For any two distinct words in this list, every finite edit path between them has at least five steps. The constructors of `Edit` implement insertion, deletion and substitution at the head. Repeated applications of `Edit.keep` lift one of these operations past an arbitrary common prefix without additional cost. The intermediate lists in `Path` have unrestricted length.

The proof computes a score by the Wagner-Fischer recurrence. The lemma `one_step` shows that one edit can decrease this score by at most one for a fixed target. The score is zero on the diagonal, so `score_le_path` bounds the length of every edit path from below. Conversely `path_score` constructs a path attaining the score. The lemma `common_prefix` proves cancellation of a common first bit, and `path_complement_iff` preserves the existence of a path of any given length under bitwise complementation.

The kernel checks both the finite comparisons (`check_code`) and agreement of the rendered list with the supplied file contents (`code16_txt`) via `decide +kernel`. The lower-bound theorem requires no assumption about a C++ executable, the runtime of a search, or the trustworthiness of a log.

This file establishes the construction and general metric lemmas. It does **not** exclude a code of size 17. That exclusion still requires the exhaustive computation described in the paper.
