"""Regenerate the C++ task counts using only Python and 11-bit distances."""
import sys
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check import distance


def layers(pool, graph):
    """Greedily color the induced compatibility graph, smallest rank first."""
    while pool:
        same = pool
        color = []
        while same:
            bit = same & -same
            v = bit.bit_length() - 1
            color.append(v)
            pool ^= bit
            same ^= bit
            same &= ~graph[v]
        yield color


def order(pool, graph, want):
    colored = [v for i, group in enumerate(layers(pool, graph), 1)
               if i >= want for v in group]
    return reversed(colored)


def relabel(edges, labels):
    graph = [0] * len(labels)
    rank = {v: i for i, v in enumerate(labels)}
    for i, x in enumerate(labels):
        graph[i] = sum(1 << rank[y] for y in edges[x])
    return graph


def main():
    size = 2048
    words = [format(i,'011b') for i in range(size)]
    edges = [set() for _ in words]
    # By common-bit cancellation, this graph indexes either zero half.
    for i, j in combinations(range(size), 2):
        if distance(words[i], words[j]) >= 5:
            edges[i].add(j)
            edges[j].add(i)
    vertices = range(size)
    prefix = relabel(edges, sorted(vertices, key=lambda x: -len(edges[x])))
    all_bits = (1 << size) - 1
    remaining = all_bits
    count = jobs = 0
    for x in order(all_bits, prefix, 9):
        count += 1
        remaining ^= 1 << x
        jobs += sum(1 for _ in order(remaining & prefix[x], prefix, 8))

    active = set(vertices)
    degree = [len(neighbors) for neighbors in edges]
    removed = []
    while active:
        x = min(active, key=lambda i: (degree[i], i))
        active.remove(x)
        removed.append(x)
        for y in edges[x] & active:
            degree[y] -= 1
    suffix = relabel(edges, removed[::-1])
    roots = sum(1 for _ in order(all_bits, suffix, 9))
    print(f'prefix first choices {count}, jobs {jobs}, suffix roots {roots}')
    if (jobs, roots) != (404987, 1487):
        raise SystemExit('FAIL partition count mismatch')
    print('PASS reconstructed partition counts from all 11-bit pairs')


if __name__ == '__main__':
    main()
