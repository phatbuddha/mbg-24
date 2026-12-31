#!/usr/bin/env python3
"""Regenerate every formula, refute it with CaDiCaL, and check the LRAT proof with the verified checker cake_lpr.
python3 certify.py --cake /path/to/cake_lpr [--workers 4] [--jobs A Q-3 ...] [--keep]
Resumable: finished jobs in certified.log are skipped. Each worker needs about 4 GB of memory and up to a few tens of GB of disk for proofs."""
import argparse,concurrent.futures as cf,hashlib,os,subprocess,sys,tempfile,time
import gen24
HERE=os.path.dirname(os.path.abspath(__file__)); LOG=os.path.join(HERE,'certified.log')
def run(job,cake,keep):
    d=tempfile.mkdtemp(prefix=job+'-',dir=os.environ.get('PROOF_DIR',HERE)); cnf,prf=d+'/f.cnf',d+'/f.lrat'
    text=gen24.make(job).dimacs(f'24/35 {job}'); open(cnf,'w').write(text); h=hashlib.sha256(text.encode()).hexdigest()
    t=time.time(); r=subprocess.run(['cadical','-q','--lrat=1','--no-binary',cnf,prf],capture_output=True,text=True); t1=time.time()-t
    if r.returncode!=20: return f'{job} {h} NOT REFUTED exit {r.returncode}'
    size=os.path.getsize(prf); t=time.time()
    out=subprocess.run([cake,'--CML_HEAP_SIZE=2500','--CML_STACK_SIZE=1000',cnf,prf],capture_output=True,text=True).stdout.strip()
    ok=out=='s VERIFIED UNSAT'
    if ok and not keep: os.remove(prf); os.remove(cnf); os.rmdir(d)
    return f'{job} {h} {"VERIFIED UNSAT" if ok else "CHECK FAILED: "+out[:200]} solve {t1:.0f}s check {time.time()-t:.0f}s proof {size/1e6:.0f}MB'
if __name__=='__main__':
    p=argparse.ArgumentParser(); p.add_argument('--cake',required=True); p.add_argument('--workers',type=int,default=2); p.add_argument('--jobs',nargs='*'); p.add_argument('--keep',action='store_true'); a=p.parse_args()
    done={l.split()[0] for l in open(LOG)if 'VERIFIED UNSAT' in l} if os.path.exists(LOG) else set()
    todo=[j for j in (a.jobs or gen24.jobs()) if j not in done]; print(len(done),'already verified,',len(todo),'to do',flush=True)
    with cf.ProcessPoolExecutor(a.workers) as ex:
        for f in cf.as_completed([ex.submit(run,j,a.cake,a.keep) for j in todo]):
            print(f.result(),flush=True); open(LOG,'a').write(f.result()+'\n')
    done={l.split()[0] for l in open(LOG) if 'VERIFIED UNSAT' in l}; print('ALL 34 VERIFIED' if done>=set(gen24.jobs()) else f'{len(done)} of 34 verified')
