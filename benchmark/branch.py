"""Make a real subproblem from the first k words of the supplied construction."""
import argparse
from itertools import combinations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from check import check, distance


def write_cnf(path, n, conflicts, need):
    # x_i selects vertex i. s(i,j) asserts at least j choices among 1,...,i.
    # Only s -> count is needed. Set the flags to the true counts for completeness.
    flags = {}
    clauses = [[-a, -b] for a, b in conflicts]
    for i in range(1, n + 1):
        for j in range(1, min(i, need) + 1):
            s = flags[i, j] = n + len(flags) + 1
            clauses.append([-s, i] + ([flags[i-1, j]] if j < i else []))
            if j > 1:
                clauses.append([-s, flags[i-1, j-1]])
    clauses.append([flags[n, need]])
    with path.open('x') as f:
        print('p cnf', n + len(flags), len(clauses), file=f)
        for clause in clauses:
            print(*clause, 0, file=f)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('k', type=int, choices=range(5, 10))
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    words = (ROOT / 'code16.txt').read_text().split()
    check(words, 16)
    k = args.k
    chosen = words[:k]
    vertices = [w for i in range(4096) for w in [format(i, '012b')]
                if all(distance(w, x) >= 5 for x in chosen)]
    n = len(vertices)
    edges, conflicts = [], []
    for i, j in combinations(range(1, n + 1), 2):
        ok = distance(vertices[i-1], vertices[j-1]) >= 5
        (edges if ok else conflicts).append((i, j))
    witness = {vertices.index(x) + 1 for x in words[k:]}
    if any(a in witness and b in witness for a, b in conflicts):
        raise ValueError('known clique missing')
    d = args.output
    d.mkdir()
    (d / 'words.txt').write_text(''.join(w + '\n' for w in vertices))
    with (d / 'branch.clq').open('x') as f:
        print('p edge', n, len(edges), file=f)
        for i, j in edges:
            print('e', i, j, file=f)
    for target in [16, 17]:
        write_cnf(d / f'total{target}.cnf', n, conflicts, target - k)
    print('fixed', k, 'vertices', n, 'edges', len(edges), 'target', 17-k)
    print('known completion to 16:', *sorted(witness))


if __name__ == '__main__':
    main()
