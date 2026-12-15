"""Inspect the supplied Lean sources and recorded results. No compilation or search."""
from pathlib import Path
import re
import sys
from statistics import median

ROOT = Path(__file__).resolve().parent
LEAN = ROOT/'lean'


def require(condition, message):
    if not condition:
        raise SystemExit('FAIL ' + message)


def audit(source_only=False):
    files = sorted(p for p in ROOT.rglob('*.lean') if 'work' not in p.relative_to(ROOT).parts)
    modules = {p.stem for p in LEAN.glob('*.lean')}
    require(len(files) == 271 and len(modules) == 270 and ROOT/'checks/Claim.lean' in files,
            'expected 270 modules and the explicit statement check')
    # A literal source scan, deliberately conservative even in comments. The word
    # "axiom" occurs in explanatory prose so check that keyword at declaration sites.
    terms = re.compile(r'\b(?:implemented_by|extern|unsafe|sorry|sorryAx|admit|run_tac)\b'
                       r'|^\s*(?:(?:private|public|protected)\s+)*axiom\b', re.M)
    calls = []
    for path in files:
        text = path.read_text()
        require(not terms.search(text), 'inspect declarations in ' + path.name)
        for mod in re.findall(r'^import (\S+)', text, re.M):
            require(mod == 'Std' or mod in modules, 'unexpected import ' + mod)
        calls.extend([path.name] * len(re.findall(r'\bnative_decide\b', text)))
    print('PASS 271 Lean files, no implemented_by, extern, unsafe or admitted steps found by scan')
    ids = [f'{i:03d}' for i in range(256)]
    require(sorted(calls) == ['NativeTable.lean']*2 + ['Shard'+i+'.lean' for i in ids],
            'unexpected native_decide sites')
    table = (LEAN/'NativeTable.lean').read_text()
    for label, check in [('all_rows_checked','tableOK'),('all_words_checked','coverage')]:
        require(f'theorem {label} : {check} = true := by native_decide' in table, label)
    join = (LEAN/'AllChunks.lean').read_text()
    require(re.findall(r'^import Shard(\d+)$',join,re.M)==ids, 'part imports')
    for i,tag in enumerate(ids):
        text = (LEAN/('Shard'+tag+'.lean')).read_text()
        require(f'theorem passed{tag} : chunk {i} = true := by native_decide' in text, tag)
        require(f'  have h{i+1} : Through {i+1} := extend h{i} passed{tag}\n' in join, 'join '+tag)
    require('  exact h256\n' in join, 'last proof')
    print('PASS 2 input checks, 256 numbered computations and 256 assembly steps')
    if source_only:
        return
    log = (ROOT/'verification.log').read_text()
    ax = re.search(r"'Edit12\.binary_edit_12_5' depends on axioms:\s*\[([^]]*)\]", log)
    names = ['all_rows_checked','all_words_checked'] + ['passed'+i for i in ids]
    expected = {'propext','Classical.choice','Quot.sound'} | {
        'Engine.'+name+'._native.native_decide.ax_1_1' for name in names}
    require(ax and len(ax[1].split(',')) == len(expected) and
            {s.strip() for s in ax[1].split(',')} == expected, 'recorded axiom inventory')
    require(set(re.findall(r'^replaying (\w+)$', log, re.M)) == modules, 'recorded replay list')
    print('PASS recorded theorem inventory, 3 standard and 258 native axioms, 270 replays')
    times = re.findall(r'Shard(\d+) passed in ([0-9.]+)s', (ROOT/'search.log').read_text())
    require(sorted(tag for tag,_ in times)==ids, 'recorded timings')
    sec = [float(t) for _,t in times]
    print(f'PASS elapsed seconds per part, min {min(sec):.1f}, median {median(sec):.1f}, max {max(sec):.1f}')
    print('Source and log inspection only. Run verify.sh on clean inputs to recompute.')


if __name__ == '__main__':
    require(sys.argv[1:] in ([], ['--source-only']), 'usage: python3 audit.py [--source-only]')
    audit('--source-only' in sys.argv[1:])
