"""Construct the proof term referencing every shard and audit the resulting theorem."""
from pathlib import Path
import os, re, sys, subprocess
ROOT = Path(__file__).resolve().parent
LEAN, BUILD = ROOT/'lean', ROOT/'work'
os.chdir(LEAN)
os.environ['LEAN_PATH'] = str(BUILD)
N = 256
shards = [f'Shard{i:03d}' for i in range(N)]
def print_source():
    imports = ''.join('import '+x+'\n' for x in shards)
    lines = ['import Assemble\n'+imports, 'namespace Edit12.Engine',
        'set_option maxRecDepth 8192', 'set_option maxHeartbeats 0',
        'theorem complete_search : Through pieces := by', '  have h0 := start']
    lines += [f'  have h{i+1} : Through {i+1} := extend h{i} passed{i:03d}' for i in range(N)]
    lines += [f'  exact h{N}', 'end Edit12.Engine']
    (LEAN/'AllChunks.lean').write_text('\n'.join(lines)+'\n')
def check_output(module):
    proc = subprocess.run(['lean','-j1','-DwarningAsError=true','-o',str(BUILD/(module+'.olean')),
                           './'+module+'.lean'], stdout=subprocess.PIPE, text=True)
    print(proc.stdout, end='', flush=True)
    proc.check_returncode()
    return proc.stdout
def verify():
    for item in shards:
        if not (BUILD/(item+'.ok')).is_file(): raise SystemExit('No completed proof for '+item)
    check_output('AllChunks')
    text = check_output('Exact')
    m = re.search(r"'Edit12\.binary_edit_12_5' depends on axioms:\s*\[([^]]*)\]",text)
    if not m: raise SystemExit('Missing axiom report')
    base = {'propext','Quot.sound','Classical.choice'}
    native = ['all_words_checked','all_rows_checked']+[f'passed{i:03d}' for i in range(N)]
    expected = {n+'._native.native_decide.ax_1_1' for n in native}
    actual = {re.sub(r'^(Edit12\.)?Engine\.', '', a.strip()) for a in m.group(1).split(',')}
    if actual != base | expected:
        raise SystemExit('Unexpected axiom list: '+str(sorted(actual ^ (base|expected))[:12]))
    print('PASS final axiom inventory, 3 standard and 258 native_decide',flush=True)
    subprocess.run(['lean','-j1','-DwarningAsError=true','../checks/Claim.lean'],check=True)
    print('PASS explicit statement for all binary words and paths',flush=True)
    checker = Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip())/'bin'/'leanchecker'
    modules = ['Lower','Branch','Reduction','Geometry','Engine','Jobs','Validate','NativeTable',
               'Sound','Evidence','Assemble','Controls',*shards,'AllChunks','Exact']
    subprocess.run([str(checker),'-v',*modules],check=True)
    print('PASS replay of',len(modules),'modules with the native_decide axioms retained')
    print('PASS Edit12.binary_edit_12_5, full maximum 16, using native_decide')
if __name__ == '__main__':
    print_source()
    if sys.argv[1:] != ['--source-only']: verify()
