"""Compile one native_decide proof per residue. Run from a private, clean checkout."""
from pathlib import Path
import sys, subprocess, hashlib, concurrent.futures, os, time, datetime, argparse, threading
ROOT = Path(__file__).resolve().parent
LEAN, BUILD = ROOT/'lean', ROOT/'work'
os.chdir(LEAN)
os.environ['LEAN_PATH'] = str(BUILD)
TOTAL = 256
LIB = BUILD / ('libJobs.dylib' if sys.platform == 'darwin' else 'libJobs.so')
parser = argparse.ArgumentParser()
parser.add_argument('-j', type=int, default=6, choices=range(1,9))
parser.add_argument('--prepare-only',action='store_true')
opts = parser.parse_args()
BUILD.mkdir(exist_ok=True)
def sha(data): return hashlib.sha256(data).hexdigest()
def runner(*args): return subprocess.run(args, check=True)
version = subprocess.check_output(['lean','--version'])
if b'version 4.31.0,' not in version: raise RuntimeError(version)
key = sha(version + b''.join(sha(p.read_bytes()).encode() for p in
          [LEAN/'Engine.lean', LEAN/'Jobs.lean', ROOT/'data'/'bans.txt',ROOT/'compile']))
stamp = BUILD/'jobs.key'
if not (stamp.exists() and stamp.read_text() == key and LIB.exists()):
    runner('sh','../compile','Engine','Jobs')
    runner('leanc','-shared','../work/Engine.o','../work/Jobs.o','-o',str(LIB))
    stamp.write_text(key)
log_lock = threading.Lock()
def log(s):
    with log_lock:
        print(datetime.datetime.now().isoformat(timespec='seconds'), s, flush=True)
def prove(i):
    name = f'Shard{i:03d}'
    source = f"""import Jobs
set_option maxHeartbeats 0
namespace Edit12.Engine
theorem passed{i:03d} : chunk {i} = true := by native_decide
#print axioms passed{i:03d}
end Edit12.Engine
"""
    src = LEAN/(name+'.lean')
    if not src.exists() or src.read_text() != source: src.write_text(source)
    if opts.prepare_only: return
    obj = BUILD/(name+'.olean')
    ok = BUILD/(name+'.ok')
    def signature(): return key+' '+sha(source.encode())+' '+sha(obj.read_bytes())
    if obj.exists() and ok.exists() and ok.read_text() == signature():
        log(f'{name} cached')
        return
    begin = time.monotonic()
    log(f'{name} starting')
    with (BUILD/(name+'.log')).open('w') as out:
        subprocess.run(['lean','-j1','-DwarningAsError=true',f'--plugin={LIB}=initialize_Jobs',
                        '-o',str(obj),src.name],stdout=out,stderr=subprocess.STDOUT,check=True)
    ok.write_text(signature())
    log(f'{name} passed in {time.monotonic()-begin:.1f}s')
order = [x for i in range(TOTAL//2) for x in (TOTAL-1-i,i)]
with concurrent.futures.ThreadPoolExecutor(max_workers=opts.j) as pool:
    pending = [pool.submit(prove,i) for i in order]
    try:
        for job in concurrent.futures.as_completed(pending): job.result()
    except BaseException:
        for job in pending: job.cancel()
        raise
log('generated' if opts.prepare_only else 'All 256 modules complete. The final theorem still requires assembly.')
