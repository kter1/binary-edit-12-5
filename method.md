# Why these searches suffice

Write E₂(12,5) for the largest number of binary words of length 12 whose pairwise Levenshtein distances are at least five. Each insertion, deletion and substitution costs one. Intermediate strings may have any length.

## Lower bound

The file [code16.txt](code16.txt) gives 16 words. The Python checker computes the distance histogram and forms the ball of radius two around each one, allowing lengths 10 through 14. These balls are disjoint exactly when every distance is at least five. Indeed, a common point yields a path of length at most four by reversing the second path. Conversely, any path of length at most four can be split into two paths of length at most two. This also shows why such a code corrects two edits.

## Reduction to 17

Any larger code contains a subset of size 17. At least nine of 17 binary words have the same first bit. Complementing **every** bit of **every** word is a distance-preserving bijection, so take this majority to start with zero. The same argument works with the final bit in a separate run. There is no requirement that both majorities occur at once.

Connect two distinct words when their distance is at least five. A permissible code is a clique in this graph. Both programs use the following elementary observation. A set of pairwise incompatible words contributes at most one word to a clique. If we need r more words, any r-clique contains at least one word outside any union of r−1 such sets.

At any node, branch over these outside words in a fixed order. In each branch include the selected word, delete previously branched words and intersect with its neighbors. A desired clique is preserved in the branch of its first outside word. It cannot recur in another branch because the first word is then absent. The words in the r−1 sets remain candidates for deeper levels. When r is one or less, branch on all candidates. This reasoning also applies when r is a lower bound on how many more words the clique needs.

## First search, by first bit

[search.cpp](search.cpp) computes distances by the edit dynamic program. It uses the same within-group adjacency for both first bits. For a common leading symbol a, the distance from ax to ay is the distance from x to y. Matching the first symbols gives that cost. Deleting one first symbol costs one plus the distance between the resulting strings, which cannot improve the cost by the triangle inequality. The insertion case is symmetric. Cross-group pairs always use all 12 bits.

The program greedily colors the candidate graph. The first r−1 colors implement the observation above. It branches through the remaining colors in reverse order. Each job fixes the first two selections. With stride 1 and offset 0, an atomic counter assigns every job once, and each worker replays the preceding deletions in the second selection.

With the `all` option, r starts at 9 and falls by one per selection. After reaching nine, the recursion continues with every available extension, even if the opposite group has too few candidates. At each size k from 9 through 11 the program also searches the common compatible pool across the divide for a clique of size 17−k. This checks 9+8, 10+7 and 11+6. Reaching 12 in the first group would abort the run and invalidate this reduction. Finishing with zero size-12 groups excludes all larger first groups as well. No shorter-length table value is needed.

## Second search, by last bit

[crosscheck.cpp](crosscheck.cpp) generates every two-edit ball using a leading sentinel bit to preserve string length. It builds conflicts by taking the union of the owner lists of all points of a ball. The conflict masks include the word itself. Their complements give open neighborhoods in the compatibility graph G. The program orders the zero-ending words by repeatedly removing a minimum-degree vertex from the subgraph of G induced by the zero-ending words still present.

The second search removes independent sets only until the desired number has been reached or no candidates remain. It partitions the work by the first selected zero-ending word. For the first nine choices it branches on zero-ending words and intersects the entire candidate set with each chosen neighborhood. **After nine choices it looks for eight additional words of either ending.** Any 17-clique with a zero-ending majority has a surviving branch at each of the first nine choices, since there are always enough zero-ending members for the independent-set observation. The rest is an unrestricted clique search. This pass uses neither a size-11 cap nor a case split for the remaining words.

## Consistency checks and limitations

Reversing a word preserves edit distance and exchanges the first and last bits. It therefore bijects first-bit groups of nine with last-bit groups of nine. For each such group it also bijects compatible candidates in the opposite class. Both the number of groups and the sum of the opposite pool sizes must agree across the two runs. The sums count candidates with multiplicity across groups.

[audit.cpp](audit.cpp) compares the pair tests on every unordered pair. It also tests both recursive searches on artificial graphs containing one complete 17-vertex set with each of the three splits, then repeats with one cross edge removed. These synthetic graphs test the recursion only. The real 16-word control runs exercise graph construction, job assignment and witness output.

[test_graphs.py](test_graphs.py) builds separate executables with `EDIT_TEST_GRAPH` defined. This replaces graph construction with a reader for synthetic edges. The prefix program still performs its degree permutation, two-level job assignment and candidate replay. The suffix program uses fixed synthetic vertex indices and still partitions the jobs by the first selection. The ordinary builds have no synthetic input path.

Each of eight seeded cases has 24 active vertices per class scattered across the bit masks, with multiple vertices per independent set and an asymmetric pattern of cross edges. A plain Python recursion enumerates cliques without coloring. It checks the intended positive and negative outcomes independently of the planted edges. The prefix comparison checks group counts, eligible groups, pool sums and completion counts. The suffix comparison checks nine-group counts, pool sums and the decision. Each emitted witness must have all 136 required edges. The three splits from 9+8 to 11+6 run through both solvers at one and six threads for both outcomes. The suffix solver alone handles the two 12+5 cases at both thread counts, bringing the total to 28 comparisons. In two separate single-threaded tests, each 12+5 fixture must cause the prefix solver to terminate with SIGABRT and its specific size-12 diagnostic. A normal exit or any other failure fails the test.

This is an exhaustive computational argument. Reproduction requires running the programs. Logs record the totals and are not standalone certificates. Both implementations rely on the same elementary clique bound and were developed in the same project. The [Lean proofs](lean/README.md) cover the construction, metric lemmas, majority normalization and abstract pruning rules. A separate [formal example](lean/OneLeaf.lean) rules out all size-17 codes containing the first nine entries of Table 1. The [full Lean proof](formal/README.md) establishes the general exclusion via a separate verified suffix search using `native_decide`. The C++ programs remain outside the formal proof.
