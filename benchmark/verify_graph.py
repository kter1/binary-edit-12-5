"""Check the canonical DIMACS file via radius-two balls, with optional OPB audit."""
import argparse
import hashlib
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check import edits

N = 4096
DIGEST = '7d1c9e55a0c1df9e039cb5ffc4c5ef0f8c9e82e910a3efdea6b20ff1911443d2'


def conflicts():
    owners = {}
    balls = []
    for i in range(N):
        ball = {z for y in edits(format(i, '012b')) for z in edits(y)}
        for z in ball:
            owners[z] = owners.get(z, 0) | (1 << i)
        balls.append(ball)
    masks = []
    for ball in balls:
        blocked = 0
        for z in ball:
            blocked |= owners[z]
        masks.append(blocked)
    return masks


def audit_graph(path, masks):
    digest = hashlib.sha256()
    count = 0
    with path.open('rb') as f:
        def require(expected):
            raw = f.readline(128)
            if raw != expected:
                raise ValueError((raw, expected))
            digest.update(raw)

        require(b'p edge 4096 5046975\n')
        for i, mask in enumerate(masks):
            for j in range(i + 1, N):
                if not (mask >> j) & 1:
                    require(f'e {i+1} {j+1}\n'.encode())
                    count += 1
        if f.read(1) or count != 5046975 or digest.hexdigest() != DIGEST:
            raise ValueError('unexpected data, edge count or digest')
    print('PASS 8386560 pairs,', count, 'edges, SHA256', digest.hexdigest())


def audit_model(path, masks):
    """Glasgow decision model, in the specific order of the benchmark build."""
    with path.open() as f:
        def require(expected):
            if f.readline() != expected + '\n':
                raise ValueError('expected ' + expected[:80])

        require('* #variable= 4096 #constraint= 3339586;')
        require('* objective')
        require(' '.join(f'1 x{i}' for i in range(1, N+1)) + ' >= 17;')
        count = 0
        for j, mask in enumerate(masks, 1):
            for i in range(1, j):
                if mask >> (i-1) & 1:
                    require(f'@noedge{i}_{j} -1 x{j} -1 x{i} >= -1 ;')
                    count += 1
        if f.read(1) or count != 3339585:
            raise ValueError('unexpected data or conflict count')
    print('PASS OPB threshold 17 and', count, 'conflicts')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('graph', type=Path)
    parser.add_argument('--model', type=Path)
    args = parser.parse_args()
    masks = conflicts()
    audit_graph(args.graph, masks)
    if args.model:
        audit_model(args.model, masks)
