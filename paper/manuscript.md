# A sharp bound for binary length-12 codes correcting two edits

*kter1*

Version 1.0.1  ·  © 2026 kter1  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> **Abstract.** The maximum size of a binary length-12 code with minimum Levenshtein distance five is 16. The lower bound was known. We improve the tabulated upper bound from 18 to 16 by excluding a code of size 17. One exhaustive search enumerates majority classes by first bit. A second selects nine words with the same last bit and allows either last bit for the remaining eight. For each search, the counts agreed across macOS with Clang and Linux with GCC. Lean checks the construction and parts of the argument. The general upper bound rests on computation.

## 1. Problem and prior bounds

Let *D*(*x*, *y*) be the least number of single-bit insertions, deletions and substitutions taking *x* to *y*. Every edit costs one. Intermediate strings may have any length. Write E₂(*n*, *d*) for the largest cardinality of a set of binary words of length *n* at pairwise distance at least *d*.

> **Theorem 1 (computer-assisted).** For unit-cost Levenshtein distance, E₂(12, 5) = 16.

Houghten, Ashlock and Lenarz studied optimal edit-metric codes [1]. Houghten’s table [2] dates the lower bound of 16 to August 2005 and the upper bound of 18 to August 2006. Yeung’s table [3] carries forward the same interval. Houghten’s sequence A230381 [4] lists E₂(*n*, 5) through *n* = 11. Theorem 1 gives the next term. The contribution relative to these tables is the upper bound.

## 2. A construction attaining the bound

Write B₂(*x*) for the set of strings reachable from *x* by at most two edits. Two balls intersect exactly when their centers are at distance at most four. Indeed, a common string gives a path of length at most four by reversing one path. Conversely, any such path splits into two segments of length at most two. Thus a code corrects up to two edits if and only if its minimum distance is at least five.

### Table 1. A 16-word code. Each entry includes its leading zeros.

```
000000000011   000000111110   000111110111   001101010010
001110011100   010001010100   011001101111   011110001011
011111100000   100001001101   100101111000   110100001110
110001110011   110110010001   111000000000   111111111110
```

The 9 + 7 pilot search produced this witness for the known bound. Direct enumeration of the 16 balls, allowing lengths 10 through 14, gives no intersection between distinct balls. A separate distance calculation gives 64, 35, 10, 8, 1 and 2 pairs at distances 5, 6, 7, 8, 9 and 11 respectively. These counts account for all 120 pairs.

---

## 3. Search reduction

Let *G* be the compatibility graph on the 4,096 binary words of length 12. Distinct words are adjacent if their distance is at least five. A code of minimum distance at least five is a clique in *G*. It suffices to exclude a 17-clique, since every larger clique contains one.

Write P₀ and P₁ for the words starting with 0 and 1. At least nine of 17 words have the same first bit. Complementing the entire code preserves distance because it maps every edit to an edit of the same cost and is its own inverse. We may therefore require at least nine words in P₀. This choice imposes no symmetry on the code itself.

For a clique *A* of size *k* in P₀, let *Q*(*A*) consist of all words in P₁ adjacent to every member of *A*. There is a 17-clique whose intersection with P₀ is exactly *A* if and only if *Q*(*A*) contains a clique of size 17 − *k*. The forward direction follows by taking the remaining words. For the converse, all cross pairs are edges by the definition of *Q*(*A*).

Wang [5] used prefix classes and completion tests for the ternary problem E₃(6, 3). Here there are two classes. Once the first class is fixed, a single induced graph determines feasibility. We generate the first class recursively, carrying its opposite pool through the recursion.

## 4. Why the branching rule is exhaustive

**Lemma 2.** Suppose a desired clique must contain at least *r* more vertices from a candidate set *P*, where *r* is positive. Set aside at most *r* − 1 independent sets in *G* on *P*. Order the vertices left over as a list *L*. For each vertex in *L*, create a branch that takes that vertex and excludes all earlier entries of *L*. Each desired clique extends exactly one branch.

**Proof.** A clique uses at most one vertex per independent set. It must therefore meet *L*. In the branch for its first member *v* in *L*, no other member is excluded, and all other members are neighbors of *v*. Earlier branches take a vertex outside the clique. Later branches exclude *v*. This proves existence and uniqueness of the branch.

### Algorithm 1. Testing a candidate set for a clique of size r

```
HasClique(P, r)
    if r = 0: return true
    if size(P) < r: return false
    L = Leftover(P, r)
    for v in L:
        delete v from P
        if HasClique(P intersect N(v), r - 1): return true
    return false
```

Here *N*(*v*) is the open neighborhood in *G*. Leftover(*P*, *r*) colors the compatibility graph on a copy of *P*. To form a color, scan the uncolored vertices in increasing rank, adding a vertex if it has no neighbor already in that color. Remove that color from the copy and repeat up to *r* − 1 times. Return the uncolored vertices in the order specified in §8. All colors set aside stay available in *P* below the branch. Lemma 2 and induction on *r* prove the decision test.

---

## 5. Prefix enumeration and proof of the upper bound

The first program computes distance by the Wagner-Fischer recurrence [7]. For prefixes of positive lengths *i* and *j*, take the minimum of three costs. Deletion and insertion add one to the entries for (*i* − 1, *j*) and (*i*, *j* − 1). Alignment adds the mismatch indicator to the entry for (*i* − 1, *j* − 1). Distance to the empty word is the other length.

For a common initial bit *a*, we have *D*(*ax*, *ay*) = *D*(*x*, *y*). Matching *a* attains the right side. The other two choices cost 1 + *D*(*x*, *ay*) and 1 + *D*(*ax*, *y*), both at least *D*(*x*, *y*) by the triangle inequality. The classes thus share an internal adjacency matrix indexed by 11-bit suffixes. All cross-class comparisons use the full words.

### Algorithm 2. Prefix search, initially Visit(empty, P0, P1)

```
Visit(A, P, Q)
    k = size(A)
    if k = 12: abort the run as inconclusive
    if k >= 9:
        record A and the result of HasClique(copy of Q, 17 - k)
    L = Leftover(P, 9 - k) if k < 9, otherwise all of P in order
    for v in L:
        delete v from P
        Visit(A with v added, P intersect N(v), Q intersect N(v))
```

Here *P* tracks available neighbors in P₀, while *Q* contains **every** common neighbor in P₁. The two intersections use the within-class and cross-class matrices respectively. A deletion from *P* leaves the parent’s *Q* unchanged. For any target first class of size at least nine, Lemma 2 gives exactly one branch at each step up to size nine. Thereafter take its first remaining member in the current list. Earlier branches add an outsider and later branches delete that member. Thus each 10- or 11-set is visited once, even if a smaller set failed its completion test.

### Table 2. Complete prefix enumeration. Each row counts unordered sets of words.

| Size k | Needed in class 1 | Cliques in class 0 | Enough candidates | Extendible sets |
|---:|---:|---:|---:|---:|
| 9 | 8 | 2,154,217,740 | 2,133,880,827 | 0 |
| 10 | 7 | 9,619,828 | 8,524,536 | 0 |
| 11 | 6 | 7,064 | 4,137 | 0 |
| 12 | 5 | 0 | 0 | 0 |

Column four tests whether |*Q*| ≥ 17 − *k*. Column five requires a clique of that size. Each labeled set counts once even if it admits several completions. The size-12 row follows from termination without an abort. Its completion test is never run.

**Conclusion of the proof.** A first class of size 12 or larger would follow the unique branch just described to depth 12 and trigger the abort. No such class exists. None of the other sizes extends to 17. Together with Table 1 this proves Theorem 1. The size-11 row and cancellation also recover E₂(11, 5) = 11 [2].

---

## 6. A second search using the final bit

The second program constructs the same compatibility graph by a different test. For each binary string of length 10 through 14, it lists the words whose radius-two balls contain the string. Two words conflict if they occur on a common list. The stored conflict mask includes the word itself. Its complement is exactly the neighborhood in *G*.

Complement the code if necessary so at least nine words lie in *Z*, the class ending in zero. This normalization is independent of the prefix search. Rank and branch orders are given in §8.

### Algorithm 3. Suffix search, initially Seek(all words, 0)

```
Seek(R, k)
    if k = 9:
        groups += 1
        pool += size(R outside Z)
        if HasClique(copy of R, 8): hits += 1
        return
    L = Leftover(R intersect Z, 9 - k)
    for v in L:
        delete v from R
        Seek(R intersect N(v), k + 1)
```

Along a branch preserving a solution, at least 9 − *k* of its remaining words lie in *Z*. Lemma 2 preserves the next choice. A one-ending word can disappear only through incompatibility. At depth nine, seek eight more words of **either** ending among all survivors. All 1,487 initial branches finished with zero hits. No upper bound on either class size is assumed.

## 7. Consistency checks

Reversing both strings preserves distance. Reversal maps each zero-prefix group of nine to a zero-suffix group of nine, and maps its compatible opposite-class candidates bijectively. In the suffix search these candidates are precisely the surviving one-ending words at depth nine. The sum counts each candidate once per group in which it is eligible.

### Table 3. Two quantities preserved under reversal.

| Quantity | First bit | Last bit |
|:---|---:|---:|
| Compatible nine-word groups | 2,154,217,740 | 2,154,217,740 |
| Sum of opposite-class pool sizes | 71,798,616,772 | 71,798,616,772 |

Both predicates agree on all 8,386,560 unordered pairs of distinct words, with 3,339,585 conflicts and 5,046,975 edges. Table 3 checks enumeration before the completion tests. Both equalities would still hold if the two completion routines incorrectly rejected every pool. Section 9 tests those decisions directly.

---

## 8. Reproducing the searches

**Prefix order.** Read a word as an unsigned integer, most significant bit first. Index both halves by the remaining 11 bits. Sort these indices by decreasing degree within P₀, breaking ties by increasing integer. Apply this permutation to both axes of both matrices. The row for *x* in the cross matrix records the neighbors of 0*x* among words 1*y*. Within either half, use the common matrix of §5.

For Leftover, continue the greedy coloring of §4 to exhaustion. Concatenate the color classes in order of creation and their members in order of selection. Visit this list backwards, stopping before the first *r* − 1 colors. When *r* ≤ 1 the entire list can branch. Use the same rule in the completion routine.

**Suffix order.** In the compatibility graph on *Z*, repeatedly remove a vertex of minimum current degree, breaking ties by the least original word. Rank the zero-ending words in reverse removal order. Append their bitwise complements in corresponding order. In both stages discard the first *r* − 1 colors from the branching list only, then visit all remaining vertices in decreasing rank.

**Parallel coverage.** The prefix program has 1,439 first choices and builds 404,987 jobs by the first two choices. For each first vertex it saves the candidates left after earlier first choices and intersection with its neighborhood. To start a job each worker deletes every preceding second choice for this first vertex, even if assigned elsewhere, then deletes the selected vertex and intersects with its neighborhood. The suffix program saves the mask after preceding root deletions and deletion of the root itself.

With stride 1 and offset 0, workers take consecutive job indices from an atomic counter. Each program joins every worker before summing 64-bit counts. The harness rejects nonzero exits, missing summaries and count mismatches. A size-12 abort terminates the process. Progress lines record starts. There is no separate per-job completion certificate. A Python reconstruction from the 11-bit distance graph recovered both partition sizes.

**Implementation.** The C++ programs use fixed arrays of 32 or 64 unsigned 64-bit blocks per set. Intersections and coloring use local bit masks without heap allocation in the recursive routines. The same Apple M2 Mac (16 GiB) ran both builds, with a 4 GiB virtual machine for Linux. Both use the flags -O3 -std=c++17 -pthread. Counts in Tables 2 and 3 agreed across builds.

### Table 4. Search times in seconds with six threads, excluding graph construction.

| Environment | Prefix | Suffix |
|:---|---:|---:|
| macOS, Apple Clang 16 | 1,047.16 | 760.34 |
| Debian 12, GCC 12.2.0 | 839.82 | 922.73 |

From the archive root, use Python 3 and a C++17 compiler. The first line disables core dumps for two deliberate abort tests. The last line checks the fixed-nine case with Lean 4.31.0.

```
ulimit -c 0
python3 -Bu reproduce.py --full --threads 6
python3 -B lean/verify.py --example
```

---

## 9. Checks on the completion tests

**A positive control.** For every nine-word first class in Table 2, we repeated the prefix test with seven words required in P₁. Of the 2,154,217,740 groups, **2,909** admitted a completion to 16. Each group counts once regardless of how many completions it admits. The corresponding test for eight words gave zero. The extra pass used all 404,987 jobs. Of the groups tested, 2,142,012,697 had at least seven candidates. The search took 613.47 seconds on macOS with six threads. Peak resident memory was about 15.7 MiB.

### Table 5. Control runs. A hit is a group with at least one completion in the tested pool.

| Search and target | Groups | Hits |
|:---|---:|---:|
| Prefix, 16, all jobs | 2,154,217,740 | 2,909 |
| Prefix, 16, sample | 1,758,469 | 3 |
| Suffix, 16, sample | 6,002,714 | 12 |

The samples select zero-based prefix jobs congruent to 73 modulo 1,000 and suffix roots congruent to 31 modulo 500. The harness checks one emitted witness from each run by dynamic programming and by disjoint balls. The samples use different groups and different completion rules.

**Direct comparison without coloring.** Fix the first two entries of Table 1. Enumerate every compatible nine-set in P₀ containing both, choosing the other seven members in increasing numerical order. For each set, try seven and eight additional words by ordinary increasing-order clique recursion. Compare the prefix routine on *Q* with this direct test. Compare the suffix routine after reversal on the full common neighborhood, allowing either last bit. These inputs omit the earlier deletions of a suffix branch.

On **5,822,777** such groups the two routines agreed with all 23,291,108 individual decisions from the uncolored test. For each pool type, 47 groups admitted seven additional words and none admitted eight. This comparison covers the specified family only.

**Fault injection.** A test on the nine Table 1 words checks that both routines find seven additional words and reject eight. In disposable builds we changed each routine in turn to set aside *r* colors instead of *r* − 1. The test caught both errors when the affected routine rejected the known positive case.

**Other controls.** Direct enumeration without coloring finds sizes 4, 5 and 8 at lengths 8, 9 and 10 and excludes the next size in each case [2]. Eight synthetic graphs use 24 active vertices in each half, testing positive and negative cases for each split from 9 + 8 through 12 + 5. One and six threads give 28 comparisons with direct enumeration. In place of the prefix decision for 12 + 5, two separate single-thread tests require the abort signal and diagnostic. Six smaller fixtures test both recursions directly.

**Separate C search.** Reversal and complementation can send a largest first- or last-bit class to the class starting with zero. If its size is *k*, each last-bit class has size at most *k*. The C search imposed these limits and found no completion for *k* = 9, 10 or 11, and no first class of size 12. After adding input and job-count checks, we reran the search with eight workers. Every count in all four rows matched the original run, including the node counts. All three programs rely on Lemma 2 and could share a logical error.

### Replaying the full prefix control and the direct comparison from the archive root

```
c++ -O3 -std=c++17 -pthread search.cpp -o search
./search 9 16 6 1 0
c++ -O3 -std=c++17 -pthread verification/plain.cpp -o plain
./plain
```

---

## 10. Formal scope and reproducibility record

**Lean.** The development verifies the construction, distance recurrence, ball criterion, reversal, complementation, cancellation, majority and abstract branching rules. For a distance-five code *s* containing the first nine words of Table 1 in row order, it proves the following theorem in the namespace Edit12.Example.

```
theorem fixed_nine_bound (s : List Word) (hs : valid s)
    (includes : ∀ x ∈ code.take 9, x ∈ s) : s.length ≤ 16
```

Seven independent sets cover 53 candidates. Short edit paths exclude every other additional word. The verifier replays five modules and checks the named theorems’ axiom lists against propext, Classical.choice and Quot.sound. The proofs use neither admitted steps nor native evaluation. The general theorem *upper_of_tree* still requires a complete refutation tree. No such tree is supplied.

**Source identification.** The archive corresponds to Git tag v1.0.1. The first line identifies the commit containing the computations. The six SHA-256 digests identify the logs for macOS C++, Linux C++, original C, revised C, the full 9 + 7 pass and the supplementary controls, in order.

```
bc0a60ae7c444757f0a8aacf7cc976acf2fa219a
9a45aa9ddedb0c84ccbad07df052c7b57b08ea00f672f329b1b6bacdc892a523
b009c92fdd3a2a50bd3273065e2371e669ca01c9be0d86dfe1050ad0d8968615
09e4255e69e00f53ee28a9924779e9c84c77610efe56ab74f1888c14bb40d83d
5f77cedb1ce21081241fc5ce9a2c57fbadc2daf354bd9b17457a87b297137c5b
8b51904fd65cade8351139e90e9582008be746ed36df1c9f82f37409ba9ea83c
a889287a0a6e1f38106d3f672726b48e830a4d0b746eb8bd39da9b608e5a51fa
```

**Disclosure.** The author selected the research goal and requested tests and critical review. AI tools contributed to the algorithms, implementation, formalization, checks and writing. The work used ChatGPT and Codex, with additional feedback from Claude, Gemini and Muse. All runs belong to this project. Outside replication and priority remain unconfirmed.

## References

[1] S. K. Houghten, D. Ashlock and J. Lenarz. Construction of optimal edit metric codes. *IEEE Information Theory Workshop*, 259-263 (2006). [doi:10.1109/ITW2.2006.323799](https://doi.org/10.1109/ITW2.2006.323799)

[2] S. K. Houghten. A table of bounds on optimal fixed-length binary edit-metric codes. Brock University. [www.cosc.brocku.ca/~shoughten/binaryedit.html](https://www.cosc.brocku.ca/~shoughten/binaryedit.html), accessed 14 December 2026.

[3] A. Yeung. Bounds on edit-metric codes. Binary fixed-length table, updated 5 December 2026. [abrahamyeung.com/edit-codes/](https://abrahamyeung.com/edit-codes/), accessed 14 December 2026.

[4] S. Houghten. Sequence [oeis.org/A230381](https://oeis.org/A230381). The On-Line Encyclopedia of Integer Sequences (2013). [Data record](https://github.com/oeis/oeisdata/blob/main/seq/A230/A230381.seq) checked 14 December 2026.

[5] Y. Wang. Exact size of optimal length-6 ternary single-edit-correcting codes. Version 1.0.0 (2026). [doi:10.5281/zenodo.24592315](https://doi.org/10.5281/zenodo.24592315)

[6] E. Tomita and T. Seki. An efficient branch-and-bound algorithm for finding a maximum clique. *DMTCS 2003*, LNCS 2731, 278-289 (2003).

[7] R. A. Wagner and M. J. Fischer. The string-to-string correction problem. *Journal of the ACM* 21(1), 168-173 (1974). [doi:10.1145/321796.321811](https://doi.org/10.1145/321796.321811)
