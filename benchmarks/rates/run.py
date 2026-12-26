"""Fresh-process, one pinned verifier, first call and subsequent 20 mean."""
import argparse, csv, ctypes as ct, hashlib, json, os, platform, re, subprocess as sp, sys, time
from pathlib import Path


WHIR={f'{name}-{fold}-{scheme}':(profile,rate,fold,scheme) for name,profile,rate in
      [('J2','low2',1),('J4','low4',2),('J8','low8',3),('C2','caplow',1)] for fold in ('53','4') for scheme in ('auto','flat')}
METHODS=['v4','taylor']+list(WHIR)
FIELDS=['baby','koala']
def require(b,msg):
    if not b: raise ValueError(msg)
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def schedule(n,start):
    for i in range(n):
        for f in FIELDS[::1 if i%2==0 else -1]:
            shift=i+9*(f=='koala')
            order=[METHODS[(j+shift)%18] for j in [0,1,17,2,16,3,15,4,14,5,13,6,12,7,11,8,10,9]]
            yield f,start+i,order
def pin(cpus):
    if os.name=='nt':
        k=ct.windll.kernel32
        mask=ct.c_size_t(sum(1<<j for j in cpus))
        require(k.SetProcessAffinityMask(ct.c_size_t(-1),mask),'pin process')
        p=ct.c_size_t();s=ct.c_size_t()
        require(k.GetProcessAffinityMask(ct.c_size_t(-1),ct.byref(p),ct.byref(s)) and p.value==mask.value,'mask')
    else:
        os.sched_setaffinity(0,set(cpus))
        require(os.sched_getaffinity(0)==set(cpus),'mask')
def sample(work,cpu,f,seed,m):
    cpu=str(cpu)
    ext='.exe' if os.name=='nt' else ''
    if m in WHIR:
        profile,rate,fold,scheme=WHIR[m]
        cmd=['sha'+ext,f,profile,str(seed),'random']
    else:
        pr,profile=('v4','rational') if m=='v4' else ('p1','taylor')
        cmd=[pr+'_'+f+ext,profile,str(seed),'21','random']
        fold='4'
        scheme='na'
    cmd[0]=str((work/'bin'/cmd[0]).resolve())
    env = {k:v for k,v in os.environ.items() if not k.startswith(("CS_","DUEL_","COL_","WHIR_","ROW_TRACE","P1_"))}
    env.update(CST_VERIFY_CPU=cpu,RAYON_NUM_THREADS="8",COL_HASH="sha256",DUEL_TARGET="130",DUEL_FOLD=fold,DUEL_RATES=scheme)
    p=sp.run(cmd,capture_output=True,env=env)
    text=(p.stdout+p.stderr).decode('utf8',errors='replace')
    require(p.returncode==0,text[-1200:])
    d=dict(re.findall(r"\b(\w+)=([^\s]+)",text))
    require(d['seed']==str(seed) and d['verify_reps']=='21' and d['verify_workers']=='1' and
            d['tamper']=='rejected' and d['verify_cpu']==d['cpu_before']==d['cpu_after']==cpu,text)
    require(re.fullmatch('[0-9a-f]{64}',d['fixture_sha256']),text)
    if m in WHIR:
        require(d['field']==f and d['fixture']=='random' and d['threads']=='8' and d['point']=='base' and
            d['hash']=='SHA256' and d['profile']==profile and d['folding']==fold and
            d['per_term']=='130' and d['log_inverse_rate']==str(rate) and d['budget']=='11' and
            int(d['max_pow'])<=11 and float(d['upstream_algebraic_bits'])>=128,text)
        rates=[int(x) for x in re.findall(r'\d+',re.search(r'rates=\[(.*?)\]',text)[1])]
        require(d['flat']==str(scheme=='flat').lower() and len(rates)>0, text)
        require(all(t==rate for t in rates) if scheme=='flat' else any(t!=rate for t in rates),text)
        c,o,v=map(int,[d['commit_ns'],d['open_ns'],d['verify_ns']])
        require(c+o==int(d['total_ns']) and int(d['total_bytes'])==int(d['cm_bytes'])+int(d['whir_bytes']),text)
        queries=' '.join(re.findall(r'\d+',re.search(r'queries=\[(.*?)\]',text)[1]))
    else:
        require(d['field']==f.capitalize()+'Bear' and d['workers']=='8' and d['config']==('standard' if m=='v4' else 'taylor') and d['wire_bits']=='31' and d['random']=='true',text)
        require(d['profile'].lower()==profile and int(d['total_bytes'])<=int(d['max_bytes']),text)
        if m=='v4':require(d['unfused']==d['copy_tail']=='false',text)
        c,o,v=map(int,[d['bench_commit_ns'],d['prove_ns'],d['bench_verify_ns']])
        queries=''
        rates=[]
    x,y=map(int,[d['first_verify_ns'],d['all_verify_ns']])
    require(y//21==v and min(x,y-x,c,o)>0,text)
    return dict(field=f,seed=seed,method=m,fixture_sha256=d['fixture_sha256'],public_value=d['public_value'],
        edge=d['edge'],proof_hash=d.get('proof_hash',''),proof_bytes=d['total_bytes'],setup_ns=d['setup_ns'],
        commit_ns=c,open_ns=o,first_ns=x,all21_ns=y,cpu_before=d['cpu_before'],cpu_after=d['cpu_after'],
        workers=8,verify_workers=1,verify_reps=21,tamper=d['tamper'],queries=queries,rates=' '.join(map(str,rates)),
        upstream_bits=d.get('upstream_algebraic_bits',''),max_pow=d.get('max_pow',''))
def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('work',type=Path)
    parser.add_argument('out',type=Path)
    parser.add_argument('--cpus',default="0,1,10,11,12,13,14,15")
    parser.add_argument('--cpu',type=int,default=12)
    parser.add_argument('--seeds',type=int,default=36)
    a=parser.parse_args()
    cpus=list(map(int,a.cpus.split(',')))
    require(len(cpus)==len(set(cpus))==8 and a.cpu in cpus and a.seeds in (18,36),'schedule')
    require(sha(a.work/'timers.patch')==sha(Path(__file__).resolve().with_name('timers.patch')), 'driver patch mismatch')
    pin(cpus)
    if os.name=='nt':
        import winreg
        with winreg.OpenKey(winreg.HKEY_LOCAL_MACHINE,r'HARDWARE\DESCRIPTION\System\CentralProcessor\0') as k:
            model=winreg.QueryValueEx(k,'ProcessorNameString')[0].strip()
    else:
        model=re.search(r'model name\s+:\s*(.+)',Path('/proc/cpuinfo').read_text())[1]
    wp=a.work.resolve()
    runmeta=dict(cpus=cpus,verifier_cpu=a.cpu,prover_workers=8,model=model,logical=os.cpu_count(),
        os=platform.platform(),python=platform.python_version(),rust=sp.check_output(['rustc','-vV'],text=True),
        compiler='-C target-cpu=native; release; thin LTO; locked',reps=21,n=2**20,first=72100,samples=a.seeds,
        excluded_warmup_seed=71100,order=METHODS,patch_sha256=sha(wp/'timers.patch'),
        executable_sha256={p.name:sha(p) for p in sorted((wp/'bin').glob('*'))})
    a.out.mkdir(parents=True,exist_ok=False)
    (a.out/'environment.json').write_text(json.dumps(runmeta,indent=2)+'\n',encoding='utf8')
    for name,count,start in [('warmup',1,71100),('raw',a.seeds,72100)]:
        t0=time.perf_counter()
        with (a.out/(name+'.csv')).open('w',newline='',encoding='utf8') as fp:
            writer=None
            for f,s,order in schedule(count,start):
                fixtures=set()
                for j,m in enumerate(order):
                    r=sample(wp,a.cpu,f,s,m)
                    r['slot']=j
                    fixtures.add((r['fixture_sha256'],r['edge'],r['public_value']))
                    if writer is None:
                        writer=csv.DictWriter(fp,fieldnames=list(r))
                        writer.writeheader()
                    writer.writerow(r)
                    fp.flush()
                require(len(fixtures)==1,(f,s))
                print(name,f,s,round(time.perf_counter()-t0,3),flush=True)
if __name__=='__main__':main()