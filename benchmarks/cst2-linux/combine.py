"""Cross-check both independent 24-seed runs and pool without discarding observations."""
import argparse, json, csv
from pathlib import Path
from bench import ROOT, FIELDS, METHODS, require
from stats import analyze, validate, write

def combine(a,b,out):
    require(out.resolve() not in {a.resolve(),b.resolve()},"need a separate output directory")
    env=[json.loads((d/'environment.json').read_text(encoding='utf-8')) for d in (a,b)]
    for key in ('binaries_sha256','platform','cpu','n','workers','hash',
                'verify_reps','verify_cpu','fixture','whir_fold','whir_target','samples','methods'):
        require(env[0][key]==env[1][key],key)
    require(env[0]["allowed_cpus"]==env[1]["allowed_cpus"],"topology")
    require(not any(e["smoke"] for e in env), "smoke in full runs")
    require(env[0]['samples']==24 and env[1]['first']==env[0]['first']+24,"unexpected schedule")
    blocks=[]
    result=[]
    for run,d in enumerate((a,b),1):
        data=validate(d)
        analyze(d,data)
        result+=data
        for r in csv.DictReader((d/"pairs.csv").open(encoding="utf-8")):
            if r["metric"] in ("prove_ms","online_ms","setup_prove_ms","verify_ms","proof_bytes"):
                blocks.append(dict(run=run,**r))
    require(len(result)==576,"incomplete runs")
    require(len({(r["seed"],r["field"],r["method"]) for r in result})==576,"duplicate workloads")
    for f in FIELDS:
        group=[x for x in result if x['field']==f]
        for m in METHODS:
            sub=[r for r in group if r['method']==m]
            require(all(sum(r['slot']==j for r in sub)==8 for j in range(6)),"order")
    require(all(a["time_ns"] < b["time_ns"] for a,b in zip(result,result[1:])), "overlap")
    out.mkdir(exist_ok=True)
    write(out/'runs.csv',blocks)
    write(out/'raw.csv',result)
    analyze(out,result)
    print("576 distinct valid runs, 48 seeds per method per field, 8 occurrences per position.")
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('first',type=Path,nargs='?',default=ROOT/'results')
    p.add_argument('second',type=Path,nargs='?',default=ROOT/'repeat')
    p.add_argument('output',type=Path,nargs='?',default=ROOT/'pooled')
    args=p.parse_args()
    combine(args.first,args.second,args.output)

