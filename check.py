"""Check a binary 12-bit code by disjoint edit balls. Read one word per line."""
import sys
from collections import Counter
from itertools import combinations


def distance(x, y):
    """Unit edit costs on all prefixes, independent of the ball enumeration."""
    prev = list(range(len(y) + 1))
    for i, a in enumerate(x, 1):
        row = [i]
        for j, b in enumerate(y, 1):
            row.append(min(prev[j] + 1, row[-1] + 1, prev[j-1] + (a != b)))
        prev = row
    return prev[-1]


def edits(w):
    yield w
    for i, bit in enumerate(w):
        yield w[:i] + w[i + 1:]
        yield w[:i] + ("1" if bit == "0" else "0") + w[i + 1:]
    for i in range(len(w) + 1):
        for bit in "01":
            yield w[:i] + bit + w[i:]


def check(words, size):
    if len(words) != size or len(set(words)) != size or size < 1:
        raise SystemExit(f"Expected {size} distinct words")
    seen = {}
    for w in words:
        if len(w) != 12 or set(w) - set("01"):
            raise SystemExit(f"Invalid word {w!r}")
        # A path of at most four edits has a midpoint within two edits
        # of both ends. Include shorter paths and intermediate lengths.
        ball = {v for u in edits(w) for v in edits(u)}
        for v in ball:
            if v in seen:
                raise SystemExit(f"{w} and {seen[v]} are both within two edits of {v}")
            seen[v] = w
    counts = Counter(distance(x, y) for x, y in combinations(words, 2))
    if any(d < 5 for d in counts):
        raise SystemExit("Distance calculation disagrees with ball check")
    print(f"PASS: {size} words, {size * (size - 1) // 2} pairs at distance >= 5")
    print("Pair distances:", dict(sorted(counts.items())))
    return counts


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python3 check.py SIZE < words.txt")
    check(sys.stdin.read().split(), int(sys.argv[1]))
