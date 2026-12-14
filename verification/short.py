"""Uncolored checks on smaller fixed lengths. Run from any directory."""
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check import distance


def test(length, known):
    words = [format(x, f'0{length}b') for x in range(1 << length)]
    # Forward edges suffice because cliques are enumerated in increasing order.
    after = [0] * len(words)
    for i, j in combinations(range(len(words)), 2):
        if distance(words[i], words[j]) >= 5:
            after[i] |= 1 << j

    def contains(p, k):
        if k == 1:
            return bool(p)
        while p.bit_count() >= k:
            bit = p & -p
            p ^= bit
            if contains(p & after[bit.bit_length() - 1], k - 1):
                return True
        return False

    for k in [known, known + 1]:
        answer = contains((1 << len(words)) - 1, k)
        print(f'length {length} target {k} exists {answer}', flush=True)
        if answer != (k == known):
            raise SystemExit('FAIL unexpected answer')


if __name__ == '__main__':
    for n, size in [(8, 4), (9, 5), (10, 8)]:
        test(n, size)
