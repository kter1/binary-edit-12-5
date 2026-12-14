"""Exercise the compiled search paths against a small, uncolored Python oracle.

The test programs use -DEDIT_TEST_GRAPH. Their printed binary strings represent
vertex IDs only. They cannot supply evidence for the distance-5 lower bound.
"""
import os
from itertools import combinations
from pathlib import Path
import signal
import random
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
HALF = 2048


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def fixtures():
    """Two isomorphic halves and an asymmetric cut, scattered across bit blocks."""
    rng = random.Random(152)
    for k in range(9, 13):
        for broken in (False, True):
            ids = rng.sample(range(HALF), 24)
            edges = set()
            for i, j in combinations(range(24), 2):
                # Residues are independent sets. The first k form a clique.
                if i % k != j % k and (j < k or rng.random() < 0.72):
                    for base in (0, HALF):
                        edges.add(tuple(sorted((base + ids[i], base + ids[j]))))
            for i, u in enumerate(ids):
                for j, v in enumerate(ids):
                    if i < k and j < 17 - k:
                        keep = not (broken and i == j == 0)
                    else:
                        keep = rng.random() < 0.22
                    if keep:
                        edges.add((u, HALF + v))
            yield k, broken, set(ids), edges


def cliques(graph, available, need):
    """Plain exhaustive enumeration, with no coloring or graph relabeling."""
    if need == 0:
        yield ()
        return
    remaining = available.copy()
    while len(remaining) >= need:
        x = remaining.pop()
        for tail in cliques(graph, remaining & graph[x], need - 1):
            yield (x,) + tail


def oracle(first, edges):
    second = {i + HALF for i in first}
    graph = {i: set() for i in first | second}
    for a, b in edges:
        graph[a].add(b)
        graph[b].add(a)
    rows = {}
    for n in range(9, 13):
        groups = eligible = pool = completions = 0
        for group in cliques(graph, first, n):
            groups += 1
            opp = second.intersection(*(graph[i] for i in group))
            pool += len(opp)
            eligible += len(opp) >= 17 - n
            completions += any(cliques(graph, opp, 17 - n))
        rows[n] = (groups, eligible, pool, completions)
    return rows


def trial(exe, threads, data, rows, broken, edges, case):
    prefix = exe.name == 'search'
    args = ['9', '17', str(threads), '1', '0', 'all'] if prefix else [
        '17', str(threads), '1', '0']
    run = subprocess.run([str(exe), *args], input=data, capture_output=True,
                         text=True, check=True, timeout=60)
    label = f'{case}, {exe.name}, {threads} thread(s)'
    require('SYNTHETIC GRAPH ONLY' in run.stderr, label + ': wrong binary')
    if prefix:
        found = re.findall(
            r'^k (\d+) target 17 stride 1 off 0 first sets (\d+) eligible (\d+) '
            r'pool total (\d+) completed (\d+)$', run.stderr, re.M)
        actual = {int(n): tuple(map(int, row)) for n, *row in found}
        require(len(found) == 4 and actual == rows, f'{label}: {actual} vs {rows}')
    else:
        match = re.search(r'groups (\d+) pool (\d+) hits (\d+)', run.stderr)
        require(match, label + ': missing result')
        groups, pool, hits = map(int, match.groups())
        require((groups, pool) == (rows[9][0], rows[9][2]), label + ': counts')
        require(bool(hits) != broken, label + ': decision')
    output = run.stdout.split()
    if broken:
        require(not output, label + ': false witness')
    else:
        require(len(output) == 17 and all(re.fullmatch('[01]{12}', s) for s in output),
                label + ': malformed witness')
        ids = sorted(int(s, 2) for s in output)
        require(all(pair in edges for pair in combinations(ids, 2)),
                label + ': missing edge or duplicate vertex')


def test_graphs():
    with TemporaryDirectory() as folder:
        prefix, suffix = [Path(folder) / n for n in ('search', 'crosscheck')]
        for exe in (prefix, suffix):
            subprocess.run([os.environ.get('CXX', 'c++'), '-O3', '-std=c++17',
                            '-pthread', '-DEDIT_TEST_GRAPH',
                            str(HERE / (exe.name + '.cpp')), '-o', str(exe)], check=True)
        runs = 0
        for k, broken, first, edges in fixtures():
            case = f'{k}+{17-k} ' + ('negative' if broken else 'positive')
            rows = oracle(first, edges)
            require(rows[k][0] > 0 and sum(r[3] for r in rows.values()) == int(not broken)
                    and rows[k][3] == int(not broken), case + ': unexpected fixture')
            data = ''.join(f'{a} {b}\n' for a, b in sorted(edges))
            if k == 12:
                # A discovered 12-clique must stop this reduction as inconclusive.
                trap = subprocess.run([str(prefix), '9', '17', '1', '1', '0', 'all'],
                                      input=data, capture_output=True, text=True, timeout=60)
                require(trap.returncode == -signal.SIGABRT and
                        'found 12 in one prefix class, bound failed' in trap.stderr,
                        case + ': expected size-12 safety abort')
                print('PASS prefix safety abort ' + case)
            for threads in (1, 6):
                # A prefix group of size 12 deliberately aborts the first solver.
                for exe in ((suffix,) if k == 12 else (prefix, suffix)):
                    trial(exe, threads, data, rows, broken, edges, case)
                    runs += 1
            print(f'PASS {case}, nine-word groups {rows[9][0]}')
        require(runs == 28, 'incomplete synthetic test matrix')
        print(f'PASS {runs} synthetic runs against plain enumeration')


if __name__ == '__main__':
    test_graphs()
