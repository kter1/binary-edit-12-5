# A sharp bound for binary length-12 codes correcting two edits

**E₂(12,5) = 16**

*kter1*

Version 2.0.1  ·  [DOI 10.5281/zenodo.25265755](https://doi.org/10.5281/zenodo.25265755)  ·  2026-12-16  ·  © 2026 kter1  ·  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

[github.com/kter1/binary-edit-12-5](https://github.com/kter1/binary-edit-12-5)  ·  [Report a replication or discrepancy on GitHub Issues](https://github.com/kter1/binary-edit-12-5/issues)

> **Abstract.** We prove E₂(12,5) = 16: the largest binary length-12 code with minimum Levenshtein distance at least five has 16 words. A code of size 16 was known. The contribution is the exclusion of 17. The Lean kernel checks the construction and the logic of the search. The upper bound also relies on the compiler, native toolchain and runtime for two input checks and 256 search computations using native_decide.

## 1. Problem and prior bounds

Let *D*(*x*, *y*) be the least number of single-bit insertions, deletions and substitutions taking *x* to *y*. Every edit costs one. Intermediate strings may have any length. Write E₂(*n*, *d*) for the largest cardinality of a set of binary words of length *n* at pairwise distance at least *d*.

> **Theorem 1 (computer-assisted).** For unit-cost Levenshtein distance, E₂(12,5) = 16.

**Guide to the proof.** Sections 10 and 11 give the Lean proof of both bounds and its trust assumptions. Sections 3–9 describe separate C and C++ checks. All four searches use the same coloring bound.

Houghten, Ashlock and Lenarz studied optimal edit codes [1]. Houghten’s table [2] dates the lower bound 16 to 2005 and the upper bound 18 to 2006. Yeung’s table [3] retained that interval. Version 1.0.2 of this paper [8] reported the exhaustive search that ruled out 17. Theorem 1 gives the next term after length 11 in the cited record of A230381 [4]. See also Yeung [10] on coding agents in coding theory.

## 2. A construction attaining the bound

Write B₂(*x*) for the set of strings reachable from *x* by at most two edits. Two balls intersect exactly when their centers are at distance at most four. Indeed, a common string gives a path of length at most four by reversing one path. Conversely, any such path splits into two segments of length at most two. Thus a code corrects up to two edits if and only if its minimum distance is at least five.

### Table 1. A 16-word code. Each entry includes its leading zeros.

```
000000000011   000000111110   000111110111   001101010010
001110011100   010001010100   011001101111   011110001011
011111100000   100001001101   100101111000   110100001110
110001110011   110110010001   111000000000   111111111110
```

The 9 + 7 pilot search produced this witness. The 16 radius-two balls are disjoint. Among the 120 pairs, the counts at distances 5, 6, 7, 8, 9 and 11 are 64, 35, 10, 8, 1 and 2, respectively.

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

Here *N*(*v*) is the open neighborhood of *v*. To form one color, scan the uncolored vertices in increasing rank and accept each vertex with no neighbor already in this color. The selected vertices form an independent set. The two searches use different branch orders (§8). Both set aside the first *r* − 1 colors, or all colors if fewer exist, only when forming *L*. Those vertices remain in *P* for recursion. Lemma 2 and induction on *r* prove the decision test. See [6] for related coloring bounds.

---

## 5. Prefix enumeration and computational upper bound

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

**Prefix result.** A first class of size 12 or larger would reach depth 12 and trigger the abort. None did, and no smaller majority class extended to 17. This computational argument corroborates the Lean proof in §10. The size-11 row and cancellation also recover E₂(11, 5) = 11 [2].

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

Use Python 3 and a C++17 compiler at the archive root. Disable core dumps for the abort tests. The last command checks an earlier fixed-nine example in lean/. The full proof uses formal/ (§11).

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

**Separate C search.** Reversal and complementation can send a largest first- or last-bit class to the class starting with zero. If its size is *k*, each last-bit class has size at most *k*. With these limits the C search found no completion for *k* = 9, 10 or 11 and no first class of size 12. The revised C verifier validates inputs and compares the completed and scheduled job counts. A full rerun with eight workers matched every count in the original four rows. All three programs rely on Lemma 2. The Lean proof in §10 checks the rule separately.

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

## 10. Both bounds in Lean 4 with native_decide

The theorem **Edit12.binary_edit_12_5** in formal/lean/Exact.lean quantifies over arbitrary codes. It assumes no fixed words and no prescribed split. The following definitions from Lower.lean and Reduction.lean specify what the theorem counts.

```
abbrev Word := List Bool
inductive Edit : Word → Word → Prop
  | del (a : Bool) (x : Word) : Edit (a :: x) x
  | ins (a : Bool) (x : Word) : Edit x (a :: x)
  | sub (a b : Bool) (x : Word) : a ≠ b → Edit (a :: x) (b :: x)
  | keep (a : Bool) {x y : Word} : Edit x y → Edit (a :: x) (a :: y)
inductive Path : Word → Word → Nat → Prop
  | nil (x : Word) : Path x x 0
  | cons {x y z : Word} {n : Nat} : Edit x y → Path y z n → Path x z (n + 1)
```

Each step costs one. The *keep* constructor places an edit after an unchanged bit and can be applied repeatedly. It adds no step to the path. An intermediate word may have any length. The predicate *Clique* requires compatibility for every pair of distinct entries.

```
def compatible (x y : Word) : Prop := ∀ n, Path x y n → 5 ≤ n
def valid (s : List Word) : Prop :=
  s.Nodup ∧ (∀ x ∈ s, x.length = 12) ∧ Clique compatible s
```

### Theorem statement in the Edit12 namespace

```
theorem binary_edit_12_5 :
    (∃ s : List Word, valid s ∧ s.length = 16) ∧
      ∀ s : List Word, valid s → s.length ≤ 16
```

**Lower bound.** The kernel checks the displayed construction against code16.txt and evaluates the required distance comparisons. The lemma *score_le_path* bounds the length of every edit path from below. The release checks compare all 16 entries of Table 1 with the same text file.

**Upper bound.** Complementation lets us require nine zero-ending words. With *m* of these still needed, the Lean search sets aside up to *m* − 1 independent sets in a copy of that class. If the copy is empty the quota is impossible. Otherwise Lemma 2 supplies the pivots. Taking a pivot restricts the pool to its neighbors and decreases both requirements. Skipping it deletes only that pivot. When the quota reaches zero, the same rule applies to the entire pool, including any further zero-ending words. Induction proves that a successful check refutes the state.

**Coverage.** The initial pivots are partitioned by rank modulo 256. Every part tests its own pivots and still removes all earlier pivots in order. Lean proves that success for every residue implies success for the unsplit search. Neither worker counts nor log totals enter the theorem.

---

## 11. Computation and trust assumptions

**Graph inputs.** Lean checks the supplied vertex order and conflict masks. Every 12-bit word must occur, and words ending in zero must map into the designated half. It constructs paths of at most two edits. A shared endpoint certifies a conflict by §2. The row check and its soundness proof ensure that taking a pivot preserves every compatible neighbor and that a color cannot contain two compatible words. No correctness assumption about the mask generator is needed.

**Limits.** Each pivot loop has fuel for 4,096 iterations. An unresolved branching mask at exhaustion returns failure. A separate limit of 2,048 steps per color merely ends that color early. A smaller independent set still satisfies Lemma 2.

### Recompute from a fresh extraction with Lean 4.31.0 and Python 3

```
python3 -B formal/audit.py
sh formal/verify.sh 6
```

The ZIP contains no compiled modules or native libraries. The first command inspects the sources and recorded results in formal/search.log and formal/verification.log. The second builds the Lean code and runs all computations. It refuses an existing work directory by default. The optional flag **--resume** permits reuse of completed parts in a trusted working copy after fingerprint checks. The assembly imports all 256 parts and uses each numbered theorem. A separate check in formal/checks/Claim.lean expands the validity conditions and applies the result.

### Table 6. Wall times for the six-worker Lean search on one computer

| Measurement | Value | Source |
|---|---:|---:|
| All 256 parts | 7 h 58 min 46 s | search.log |
| Shortest part | 141.7 s | search.log |
| Median part | 548.7 s | search.log |
| Longest part | 3,535.4 s | search.log |

The original search used an Apple M2 with 16 GiB of RAM on macOS. The same installation reports macOS 26.6.2 and Clang 22.1.4 through leanc. The build compiles generated C at -O3. Peak memory was not recorded. Per-part times overlap because workers run concurrently.

**Trust assumptions.** The upper bound uses propext, Classical.choice and Quot.sound and 258 compiler-generated axioms [9]. Two native_decide calls check the inputs and 256 check search parts. This trusts the Lean compiler, native toolchain and runtime. The scan of 271 Lean files under formal/ found no implemented_by, extern or unsafe declarations. It excludes the toolchain and standard library.

**Replay.** The scan covers 270 modules plus the standalone statement check in Claim.lean. The toolchain’s leanchecker replayed the modules and then the theorem with its imports in a fresh environment. Both replays retain the native results as axioms. Only a fresh computation repeats the search. See formal/verification.log, lines 289–549.

---

## 12. Archive and provenance

**Checks.** The Mac spot check rebuilt parts 000, 128 and 255 with Apple Clang 16 at -O2. A later [Linux x86-64 run](https://github.com/kter1/binary-edit-12-5/blob/main/verification/linux-run.txt) repeated all 256 parts and the C and C++ searches on separate hardware. Both runs were internal. On the unrestricted graph, Glasgow and MoMC reached their time limits without settling the bound (benchmark/results.txt).

**Archive.** [Release v2.0.1](https://github.com/kter1/binary-edit-12-5/releases/tag/v2.0.1) provides **binary-edit-12-5-2.0.1.zip**. The proof and original logs are unchanged from [v2.0.0](https://doi.org/10.5281/zenodo.25242112). The first line below identifies the v1.0.1 C rerun source. The second identifies the v2.0.0 Lean release. The eight SHA-256 digests follow in order (macOS C++, Linux C++, original C, revised C, full 9 + 7, supplementary controls, Lean search, Lean assembly).

```
bc0a60ae7c444757f0a8aacf7cc976acf2fa219a
2fc7e075e3fb403025940d7f5a73736f32a5ffd2
9a45aa9ddedb0c84ccbad07df052c7b57b08ea00f672f329b1b6bacdc892a523
b009c92fdd3a2a50bd3273065e2371e669ca01c9be0d86dfe1050ad0d8968615
09e4255e69e00f53ee28a9924779e9c84c77610efe56ab74f1888c14bb40d83d
5f77cedb1ce21081241fc5ce9a2c57fbadc2daf354bd9b17457a87b297137c5b
8b51904fd65cade8351139e90e9582008be746ed36df1c9f82f37409ba9ea83c
a889287a0a6e1f38106d3f672726b48e830a4d0b746eb8bd39da9b608e5a51fa
954b4b2eb44846ce6a49706de565c9510f4a9160fb3209cc78b959d46c12b75a
df99de35f96289fe1de4ae49fed6015fab3c93e750e13b7a724269ff2265d013
```

**AI assistance.** The author chose the problem and requested tests and critical review. ChatGPT and Codex helped with algorithms, testing and writing. Codex implemented the Lean search, developed the proof and ran the checks. Claude wrote the separate C verifier and ran its first full search. Codex revised the driver and repeated the full search. DeepSeek, Gemini and Muse provided feedback. External replication and priority remain unconfirmed.

## References

[1] S. K. Houghten, D. Ashlock and J. Lenarz. Construction of optimal edit metric codes. *IEEE Information Theory Workshop*, 259-263 (2006). [doi:10.1109/ITW2.2006.323799](https://doi.org/10.1109/ITW2.2006.323799)

[2] S. K. Houghten. A table of bounds on optimal fixed-length binary edit-metric codes. Brock University. [www.cosc.brocku.ca/~shoughten/binaryedit.html](https://www.cosc.brocku.ca/~shoughten/binaryedit.html), accessed 14 December 2026.

[3] A. Yeung. Bounds on edit-metric codes. Binary fixed-length table, updated 5 December 2026. [abrahamyeung.com/edit-codes/](https://abrahamyeung.com/edit-codes/), accessed 14 December 2026.

[4] S. Houghten. Sequence [oeis.org/A230381](https://oeis.org/A230381). The On-Line Encyclopedia of Integer Sequences (2013). [Data record](https://github.com/oeis/oeisdata/blob/main/seq/A230/A230381.seq) checked 14 December 2026.

[5] Y. Wang. Exact size of optimal length-6 ternary single-edit-correcting codes, E₃(6, 3) = 35. Version 1.0.0 (2026). [doi:10.5281/zenodo.24592315](https://doi.org/10.5281/zenodo.24592315)

[6] E. Tomita and T. Seki. An efficient branch-and-bound algorithm for finding a maximum clique. *DMTCS 2003*, LNCS 2731, 278-289 (2003).

[7] R. A. Wagner and M. J. Fischer. The string-to-string correction problem. *Journal of the ACM* 21(1), 168-173 (1974). [doi:10.1145/321796.321811](https://doi.org/10.1145/321796.321811)

[8] kter1. A sharp bound for binary length-12 codes correcting two edits. Version 1.0.2, Zenodo (2026). [doi:10.5281/zenodo.25214976](https://doi.org/10.5281/zenodo.25214976)

[9] Lean Language Reference. Axioms and the native_decide tactic. [lean-lang.org/doc/reference/latest/Axioms/](https://lean-lang.org/doc/reference/latest/Axioms/), accessed 15 December 2026.

[10] A. Yeung. Coding agents for coding theory (2026). [arXiv:2609.39081](https://arxiv.org/abs/2609.39081)
