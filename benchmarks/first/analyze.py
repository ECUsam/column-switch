"""Replay public timings or audit a fresh run with full workload and proof digests."""
from pathlib import Path
import argparse, csv, statistics as st, json, collections, re
from run import schedule, METHODS, FIELDS, WHIR, require

def read(p):
    with p.open('r',encoding='utf8',newline='') as fp: return list(csv.DictReader(fp))

def save(p,rows):
    with p.open('w',encoding='utf8',newline='') as fp:
        w=csv.DictWriter(fp,fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)

def pivot(rows,f,method,name):
    return [r[name] for r in rows if r['field']==f and r['method']==method]

def summarize(panel,src,out,numeric=False):
    meta=json.loads((panel/'environment.json').read_text())
    ref={(r['field'],r['seed'],r['method']):r for r in read(src/'reference.csv')}
    n=meta['samples']
    cpu=str(meta['verifier_cpu'])
    require(meta['first']==72100 and 0<n<=40 and n%10==0 and meta['order']==METHODS,'configuration')
    require(meta['reps']==21 and meta['n']==2**20 and meta['prover_workers']==8 and
            meta['verifier_cpu'] in meta['cpus'] and len(set(meta['cpus']))==8 and
            meta['excluded_warmup_seed']==71100,'hardware or workload')
    if numeric:
        require(n==20,'expected the 20-seed numeric export')
    for label,count,first in [('warmup',1,71100),('raw',n,72100)]:
        rows=read(panel/(label+'.csv'))
        require(len(rows)==20*count,label)
        timeline=iter(rows)
        for f,s,order in schedule(count,first):
            matched=set()
            for j,m in enumerate(order):
                r=next(timeline)
                require((r['field'],r['seed'],r['slot'],r['method'])==(f,str(s),str(j),m),r)
                key=(f,str(s),m)
                require(r['cpu_before']==r['cpu_after']==cpu and r['workers']=='8' and
                        r['verify_workers']=='1' and r['verify_reps']=='21' and r['tamper']=='rejected',key)
                if not numeric:
                    require(re.fullmatch('[0-9a-f]{64}',r['fixture_sha256']),key)
                    matched.add((r['fixture_sha256'],r['edge'],r['public_value']))
                if m in WHIR:
                    require(0<=int(r['max_pow'])<=11 and float(r['upstream_bits'])>=128 and
                            all(int(t)>0 for t in r['queries'].split()),key)
                elif label=='raw':
                    if numeric:
                        require(r['proof_bytes']==ref[key]['proof_bytes'],key)
                    else:
                        require(all(r[k]==v for k,v in ref[key].items()),key)
                for k in ('proof_bytes','setup_ns','commit_ns','open_ns','first_ns','all21_ns'):
                    r[k]=int(r[k]);require(r[k]>0,key)
                require(r['all21_ns']>r['first_ns'],key)
                r['P']=r['commit_ns']+r['open_ns']
                r['V1']=r['first_ns']
                r['V20']=(r['all21_ns']-r['first_ns'])/20
                r['V21']=r['all21_ns']/21
                r['PV1']=r['P']+r['V1']
                r['PV21']=r['P']+r['V21']
            if not numeric:
                require(len(matched)==1,(f,s))
    metrics=['P','V1','V20','V21','PV1','PV21']
    summary=[];pairs=[];whir=[]
    for f in FIELDS:
        for block in range(n//10):
            sub=[r for r in rows if r['field']==f and (int(r['seed'])-72100)//10==block]
            a=collections.Counter((r['slot'],r['method']) for r in sub)
            b=collections.Counter((r['method'],x['method']) for r,x in zip(sub,sub[1:]) if r['seed']==x['seed'])
            require(len(a)==100 and len(b)==90 and set(a.values())==set(b.values())=={1},f)
        for m in METHODS:
            def val(name):return pivot(rows,f,m,name)
            ss=dict(field=f,method=m,n=n)
            for k in metrics:ss[k+'_ms']=f'{st.median(val(k))/1e6:.6f}'
            ss['KiB']=f"{st.median(val('proof_bytes'))/1024:.4f}"
            for k in ('V1','PV1'):
                ss[k+'_p25_ms'],_,ss[k+'_p75_ms']=[f'{x/1e6:.6f}' for x in st.quantiles(val(k),n=4,method='inclusive')]
                for i in range(n//10):ss[k+f'_block{i+1}_ms']=f'{st.median(val(k)[10*i:10*(i+1)])/1e6:.6f}'
            summary.append(ss)
            print(f,m,*(ss[k+'_ms'] for k in metrics),ss['KiB'])
            if m=='v4':continue
            pair=dict(field=f,comparison=m+'_minus_v4',n=n)
            for k in metrics+['proof_bytes']:
                dif=[a-b for a,b in zip(val(k),pivot(rows,f,'v4',k))]
                pair[k+'_v4_wins']=sum(x>0 for x in dif)
                pair[k+'_ties']=sum(x==0 for x in dif)
                pair[k+'_delta_'+('bytes' if k=='proof_bytes' else 'ms')]=f'{st.median(dif)/(1 if k=="proof_bytes" else 1e6):.6f}'
                pair[k+'_ratio']=f"{st.median(x/y for x,y in zip(val(k),pivot(rows,f,'v4',k))):.6f}"
            pairs.append(pair)
            if m in WHIR:
                conf=WHIR[m]
                rec=dict(field=f,method=m,driver=conf[0],inv_rate=2**conf[1],fold=conf[2],target=130,work_budget=11)
                for k in ('queries','max_pow','upstream_bits'):
                    require(len(set(val(k)))==1,(f,m,k))
                    rec[k]=val(k)[0]
                whir.append(rec)
    out.mkdir(exist_ok=True,parents=True)
    save(out/'summary.csv',summary)
    save(out/'paired.csv',pairs)
    save(out/'profiles.csv',whir)
    evidence='reference lengths' if numeric else 'reference proofs'
    print(f'PASS {20*n} records, {2*n} field/seed pairs, {4*n} {evidence}, 20 discarded warmups.')
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--numeric',action='store_true',help='replay the public timing export without digest columns')
    parser.add_argument('panel',type=Path)
    parser.add_argument('src',type=Path)
    parser.add_argument('out',type=Path)
    args=parser.parse_args()
    summarize(args.panel,args.src,args.out,args.numeric)
