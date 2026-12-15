# A sharp bound for binary length-12 codes correcting two edits

*kter1*

Version 1.0.2  ·  [DOI 10.5281/zenodo.25214976](https://doi.org/10.5281/zenodo.25214976)  ·  © 2026 kter1  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

> **Abstract.** The maximum size of a binary length-12 code with minimum Levenshtein distance five is 16. A code of size 16 was known. We lower the tabulated upper bound from 18 to 16 by excluding a code of size 17. One search enumerates majority classes by first bit. A second selects nine words with the same last bit and allows either last bit for the remaining eight. Each search gave the same counts with Clang on macOS and GCC in a Linux virtual machine on the same Mac. Lean verifies the construction and parts of the argument. The general upper bound rests on computation.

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

Here *N*(*v*) is the open neighborhood of *v*. To form one color, scan the uncolored vertices in increasing rank and accept each vertex with no neighbor already in this color. The selected vertices form an independent set. The two searches use different branch orders (§8). Both set aside the first *r* − 1 colors, or all colors if fewer exist, only when forming *L*. Those vertices remain in *P* for recursion. Lemma 2 and induction on *r* prove the decision test.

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
    L = Leftover(P, max(1, 9 - k))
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

**Prefix ranks.** Read the last 11 bits as an unsigned integer, most significant bit first. Sort by decreasing degree in P₀, breaking ties by increasing integer. Use this ranking in both halves and on both axes of both matrices. Row *x* of the cross matrix records the neighbors of 0*x* among words 1*y*.

**Suffix ranks.** Repeatedly remove a vertex of minimum current degree from the graph on *Z*, breaking ties by least original word. Rank *Z* in reverse removal order, then append the bitwise complements in the same order. Each solver uses its own ranking in both the group and completion searches.

**Branch order.** TakeColor removes one color from *U* by the increasing-rank scan in §4 and returns its vertices in selection order. The prefix search reverses the list formed by concatenating the remaining colors. The suffix search uses decreasing rank directly.

```
Leftover(P, r)
    U = copy of P
    repeat up to r - 1 times while U is nonempty: TakeColor(U)
    if suffix search: return U in decreasing rank
    L = empty list
    while U is nonempty: append the entries of TakeColor(U) to L
    return reverse(L)
```

**Parallel coverage.** The first two prefix choices define a job. For each first vertex, save its neighbors after deleting earlier first choices. The worker deletes all preceding second choices for that vertex, even those assigned elsewhere, then deletes its own choice and intersects with its neighborhood. Each suffix task saves the mask after deletion of earlier roots and its own root.

With stride 1 and offset 0, workers draw consecutive indices from an atomic counter. Both programs join all workers before summing 64-bit counts. The harness checks exits, summaries and counts. Progress lines record starts. There is no per-job certificate. The script verification/partitions.py rebuilt the 11-bit graph and recovered 1,439 first choices, 404,987 prefix jobs and 1,487 suffix roots.

**Implementation.** The C++ programs use local masks of 32 or 64 unsigned 64-bit blocks and no recursive heap allocation. Both used -O3 -std=c++17 -pthread on one M2 Mac (16 GiB) with 4 GiB assigned to Linux. The Table 4 logs omit peak memory.

### Table 4. Search times in seconds with six threads, excluding graph construction.

| Environment | Prefix | Suffix |
|:---|---:|---:|
| macOS, Apple Clang 16 | 1,047.16 | 760.34 |
| Debian 12, GCC 12.2.0 | 839.82 | 922.73 |

Run from the archive root with Python 3 and a C++17 compiler. Disable core dumps for the two abort tests. The last command uses Lean 4.31.0 for the fixed-nine case.

```
ulimit -c 0
python3 -Bu reproduce.py --full --threads 6
python3 -B lean/verify.py --example
```

---

## 9. Checks on the completion tests

**A positive control.** We tested all 2,154,217,740 nine-word groups in Table 2 for a completion with seven words in P₁. Of these groups, 2,142,012,697 had at least seven candidates and **2,909** extended to 16. We count each group once. None extended with eight words in P₁. The pass covered all 404,987 jobs in 613.47 seconds on macOS with six threads. Peak resident memory was about 15.7 MiB.

### Table 5. Control runs. A hit is a group with at least one completion in the tested pool.

| Search and target | Groups | Hits |
|:---|---:|---:|
| Prefix, 16, all jobs | 2,154,217,740 | 2,909 |
| Prefix, 16, sample | 1,758,469 | 3 |
| Suffix, 16, sample | 6,002,714 | 12 |

Samples use zero-based prefix jobs congruent to 73 modulo 1,000 and suffix roots congruent to 31 modulo 500. The harness checks one witness per run by dynamic programming and disjoint balls. The two samples use different groups and pools.

**Direct comparison without coloring.** Enumerate the compatible nine-sets in P₀ containing the first two words of Table 1, choosing the other seven in increasing order. For each group, use increasing-order clique recursion to test for seven and eight more words. Compare the prefix routine on *Q* and the suffix routine after reversal on the full common neighborhood, with either last bit. This control retains candidates that earlier suffix branches might have deleted.

On **5,822,777** such groups the two routines agreed with all 23,291,108 individual decisions from the uncolored test. For each pool type, 47 groups admitted seven additional words and none admitted eight. This comparison covers the specified family only.

**Fault injection.** Both routines accept seven additional words and reject eight for the first nine words of Table 1. In disposable builds we set aside *r* colors instead of *r* − 1 in each routine in turn. Both changes caused the test to fail on the known positive case.

**Other controls.** Uncolored enumeration recovers maxima 4, 5 and 8 at lengths 8, 9 and 10 [2]. Eight synthetic graphs have 24 active vertices per half, with positive and negative cases for every split from 9 + 8 to 12 + 5. Tests with one and six threads give 28 comparisons to direct enumeration. Two more single-thread tests require the prefix abort signal and diagnostic for 12 + 5. Six small fixtures exercise both recursions.

**Separate C search.** Reversal and complementation can send a largest first- or last-bit class to the class starting with zero. If its size is *k*, each last-bit class has size at most *k*. With these limits the C search found no completion for *k* = 9, 10 or 11 and no first class of size 12. The revised C verifier validates inputs and compares the completed and scheduled job counts. A full rerun with eight workers matched every count in the original four rows. All three programs rely on Lemma 2 and could share a logical error.

### Replaying the positive control, direct comparison and separate C search from the archive root

```
c++ -O3 -std=c++17 -pthread search.cpp -o search
./search 9 16 6 1 0
c++ -O3 -std=c++17 -pthread verification/plain.cpp -o plain
./plain
cc -O3 -pthread -DN=12 verification/indep12.c -o indep12
./indep12 run 17 8
```

---

## 10. Formal scope and reproducibility record

**Lean.** The predicate *valid* requires a list of distinct 12-bit words with no edit path of length less than five between distinct entries. Lean verifies the construction, metric lemmas, symmetries, majority and abstract branching rules. For the first nine words of Table 1 in row order, the result in Edit12.Example is

```
theorem fixed_nine_bound (s : List Word) (hs : valid s)
    (includes : ∀ x ∈ code.take 9, x ∈ s) : s.length ≤ 16
```

Seven independent sets cover 53 candidates. Short edit paths exclude every other additional word. The verifier replays five modules and checks the named theorems’ axiom lists against propext, Classical.choice and Quot.sound. The proofs use neither admitted steps nor native evaluation. The general theorem *upper_of_tree* still requires a complete refutation tree. No such tree is supplied.

**Archive.** The [GitHub release v1.0.2](https://github.com/kter1/binary-edit-12-5/releases/tag/v1.0.2) includes **binary-edit-12-5-1.0.2.zip**, which contains the code, logs and replay instructions in verification/README.md. Below are the computation commit and six SHA-256 log digests in order (macOS C++, Linux C++, original C, revised C, full 9 + 7, supplementary controls).

```
bc0a60ae7c444757f0a8aacf7cc976acf2fa219a
9a45aa9ddedb0c84ccbad07df052c7b57b08ea00f672f329b1b6bacdc892a523
b009c92fdd3a2a50bd3273065e2371e669ca01c9be0d86dfe1050ad0d8968615
09e4255e69e00f53ee28a9924779e9c84c77610efe56ab74f1888c14bb40d83d
5f77cedb1ce21081241fc5ce9a2c57fbadc2daf354bd9b17457a87b297137c5b
8b51904fd65cade8351139e90e9582008be746ed36df1c9f82f37409ba9ea83c
a889287a0a6e1f38106d3f672726b48e830a4d0b746eb8bd39da9b608e5a51fa
```

**Disclosure.** The author selected the problem and requested tests and critical review. ChatGPT and Codex assisted with algorithms, implementation, formalization, testing and writing. Another AI assistant wrote the separate C verifier and ran its original full search. Codex revised the driver and repeated that search. DeepSeek, Gemini and Muse provided feedback. All runs were internal to this project. Outside replication and priority remain unconfirmed.

## References

[1] S. K. Houghten, D. Ashlock and J. Lenarz. Construction of optimal edit metric codes. *IEEE Information Theory Workshop*, 259-263 (2006). [doi:10.1109/ITW2.2006.323799](https://doi.org/10.1109/ITW2.2006.323799)

[2] S. K. Houghten. A table of bounds on optimal fixed-length binary edit-metric codes. Brock University. [www.cosc.brocku.ca/~shoughten/binaryedit.html](https://www.cosc.brocku.ca/~shoughten/binaryedit.html), accessed 14 December 2026.

[3] A. Yeung. Bounds on edit-metric codes. Binary fixed-length table, updated 5 December 2026. [abrahamyeung.com/edit-codes/](https://abrahamyeung.com/edit-codes/), accessed 14 December 2026.

[4] S. Houghten. Sequence [oeis.org/A230381](https://oeis.org/A230381). The On-Line Encyclopedia of Integer Sequences (2013). [Data record](https://github.com/oeis/oeisdata/blob/main/seq/A230/A230381.seq) checked 14 December 2026.

[5] Y. Wang. Exact size of optimal length-6 ternary single-edit-correcting codes, E₃(6, 3) = 35. Version 1.0.0 (2026). [doi:10.5281/zenodo.24592315](https://doi.org/10.5281/zenodo.24592315)

[6] E. Tomita and T. Seki. An efficient branch-and-bound algorithm for finding a maximum clique. *DMTCS 2003*, LNCS 2731, 278-289 (2003).

[7] R. A. Wagner and M. J. Fischer. The string-to-string correction problem. *Journal of the ACM* 21(1), 168-173 (1974). [doi:10.1145/321796.321811](https://doi.org/10.1145/321796.321811)
