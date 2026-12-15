# Solver and certificate experiments

The unrestricted input has 4,096 vertices and 5,046,975 edges. Every vertex is present. No majority rule, fixed word, degree reduction or symmetry restriction was applied to this input. See the [measurements](results.txt) for limits, timings, memory, and reported node or branch counters. Times are observations on a shared machine during other computations.

MoMC reached the 1,200-second wall limit without returning an optimum or a final branch count. A separate 75-second diagnostic showed 1,034,536 branches at its last progress update. Glasgow visited 67,861,260 nodes and stopped at the 900-second search limit. It printed `status = aborted` with process exit 0. The proof-writing trial was a separate run. Its log reached 512 MiB in 38.34 seconds including startup, with the search unfinished. No node count for that proof run is available. Dividing its file size by the other run’s node count would be misleading.

## What was checked

The [exporter](export.cpp) uses dynamic programming on all pairs of full words. Its sorted DIMACS output numbers a word by one plus its unsigned binary value. The [checker](verify_graph.py) constructs radius-two edit balls independently. It checks the exact header, every expected edge in order, the end of the file and the digest. An optional check of Glasgow's OPB decision model verifies the threshold and every nonedge inequality.

For a more manageable test, fix the first *k* words of [Table 1](../code16.txt) in row order. Keep **all** other words compatible with every fixed word, including words with either first or last bit. Relabel them in increasing binary order. A code of size 17 containing those fixed words exists exactly when the resulting graph has a clique of size 17 − *k*. The remaining words of Table 1 already provide a clique of size 16 − *k*.

| Fixed words | Remaining vertices | Edges | MoMC maximum | Glasgow target | Decision | VeriPB |
|---:|---:|---:|---:|---:|:---:|:---:|
| 6 | 388 | 31,352 | 10 | 11 | No | Verified |
| 7 | 233 | 10,058 | 9 | 10 | No | Verified |
| 8 | 113 | 2,198 | 8 | 9 | No | Verified |
| 9 | 53 | 542 | 7 | 8 | No | Verified |

These are four **nested** cases, selected because a completion to 16 is known. They do not sample the entire search uniformly. Indeed, excluding 17 in the first row already implies the other three exclusions. The positive witnesses from MoMC were decoded and checked with both edit predicates. Each induced graph and its OPB constraints were compared with the two-edit balls. VeriPB verified each infeasibility proof against that model. A clean rerun regenerated the same DIMACS files, CNFs, OPB models and Glasgow proof logs byte for byte. VeriPB verified all four proofs again. These local runs used third-party software. Outside replication remains pending.

## Reproduction

Use a scratch directory for generated files. Set ROOT to the absolute path of the extracted package. For this example, put the third-party executables on PATH. The commands show the arguments. The timing and file limits in the measurements were imposed separately. The two full searches can run for a long time. Use a supervised time limit for MoMC. The full proof-writing trial should only be repeated with a hard file-size limit in place.

- [MoMC source](https://home.mis.u-picardie.fr/~cli/MoMC2016.c), C.-M. Li and H. Jiang, May 2019 build. Compile with `clang -O3 -DMOMC MoMC2016.c -o momc`. The source hash is in the measurements.
- [Glasgow solver source](https://github.com/ciaranm/glasgow-subgraph-solver/tree/a343ae5f3e29f18b1e1f84fd0da7977fd99865e8). From its checkout, use `cmake -S . -B build -DCMAKE_BUILD_TYPE=Release` and `cmake --build build --target glasgow_clique_solver -j 3`.
- [VeriPB source](https://gitlab.com/MIAOresearch/software/VeriPB/-/tree/603d37d1518e0e43ca4526794dfa9565e6d1294e). From its checkout, use `cargo build --release --locked -j 2 --bin veripb`.
- CaDiCaL 2.1.2 and Lean 4.31.0 from the pinned toolchain. Use the same toolchain when running the LRAT checker.

```sh
c++ -std=c++17 -O3 "$ROOT/benchmark/export.cpp" -o export_graph
./export_graph > full.clq
python3 -B "$ROOT/benchmark/verify_graph.py" full.clq

# Unrestricted trials. Check the actual solver status, including "aborted".
# Use a 1,200-second outer time limit on the next command.
momc full.clq
glasgow_clique_solver --decide 17 --timeout 900 --format dimacs full.clq
```

The separate proof-size trial used Glasgow with `--format dimacs --decide 17 --timeout 60 --prove graph17 full.clq` and a 512 MiB limit per output file. Check the complete model using `python3 -B "$ROOT/benchmark/verify_graph.py" full.clq --model graph17.opb`. A partial proof log cannot certify anything.

For the completed experiments use the following loop in an empty directory. A successful decision refutation reports `status = false` and the checker must print `s VERIFIED UNSATISFIABLE`. A zero process exit alone is insufficient.

```sh
for k in 6 7 8 9; do
  python3 -B "$ROOT/benchmark/branch.py" "$k" "k$k" || exit 1
  (
    cd "k$k" &&
    momc branch.clq &&
    glasgow_clique_solver --format dimacs --decide "$((17-k))" --timeout 50 --prove sub branch.clq &&
    veripb sub.opb sub.pbp
  ) || exit 1
done
```

## SAT and runtime LRAT checking

[branch.py](branch.py) also writes two CNFs per case. Vertex variables select a clique, with a binary exclusion clause for every nonedge. An auxiliary flag at position *(i, j)* asserts that the first *i* vertices include at least *j* selected vertices. If true, the flag requires either the current vertex or the previous flag at *j*, and also the previous flag at *j* − 1. A count of zero is automatic and a count larger than the prefix is impossible. The final requested flag is asserted. Induction proves the lower bound on the number selected. Conversely, any sufficiently large clique extends to a satisfying assignment by setting flags according to its actual prefix counts.

For example, in k7, run the following commands individually. The SAT and UNSAT success codes are 10 and 20 respectively. Repeat in k8 and k9. The k6 trial exceeded the chosen resource limits.

```sh
cadical -q total16.cnf
cadical -q --lrat --no-binary total17.cnf total17.lrat
lean --run "$ROOT/benchmark/Replay.lean" total17.cnf total17.lrat
```

[Replay.lean](Replay.lean) parses the generated DIMACS subset and evaluates the standard library LRAT checker. This tests certificate handling at runtime. It produces no Lean theorem connecting the CNF to edit distance.

## A kernel-checked example and its limits

Run `python3 -B lean/verify.py --example` from the package root. [OneLeaf.lean](../lean/OneLeaf.lean) contains the entire concrete certificate and uses no solver at verification time. The seven sets come from the first coloring reported in the k9 Glasgow proof, whose comment uses zero-based positions in the sorted vertex list. Lean checks their validity directly. For each of the 4,096 words, a zero entry in the certificate requires membership in the pool. A positive entry encodes one of the nine fixed words and a sequence of alignments, insertions and deletions costing at most four. Lean proves each such route bounds the true distance from above. It also verifies that words of the same color cannot be adjacent. Thus every code containing those nine words has at most seven more words.

The test demonstrates one concrete application of the coloring rule. The full prefix calculation counts 2,154,217,740 distinct nine-word groups before larger groups are considered. Even one byte per nine-word group would require over 2 GiB. A complete proof would also need coverage, branching and pruning justifications. A full decision search with stronger pruning could have a very different size. The sample gives no reliable estimate of that size.

A possible follow-up is the [CslibFrontier clique development](https://www.cslib.io/cslib-frontier/CslibFrontier/Logics/Propositional/PseudoBoolean/Graph/Clique.html). Its graph-level theorem uses a specific ordering of nonedges and an optimization objective minimizing unselected vertices. Our Glasgow decision model instead asserts a threshold, uses a different ordering and emits named inequalities. Replaying the external proofs through this Lean development was not attempted. It would require compatible proof generation or a verified translation, plus a proof connecting the graph to the edit relation. The [full Lean proof](../formal/README.md) establishes the unrestricted bound by a separate verified search using `native_decide`.
