"""Reconstruct the Windows six-way comparison from public scalar metrics."""
import csv
from pathlib import Path
from statistics import median
from math import ceil, isfinite

root = Path(__file__).resolve().parent
with (root/'samples.csv').open(encoding='ascii', newline='') as f:
    data = list(csv.DictReader(f))
methods = ['v4','hybrid','eaa','taylor','J8','C2']
fields = ['baby','koala']
seeds = range(72100,72148)
samples = {(r['field'],r['method'],int(r['seed'])):r for r in data}
assert len(samples)==len(data)==576
for field in fields:
    for m in methods:
        rows = [samples[field,m,s] for s in seeds]
        def series(name):
            values=[float(r[name]) for r in rows]
            assert all(isfinite(x) and x>0 for x in values)
            return values
        p=series('prove_ms')
        v=series('verify_ms')
        size=series('proof_bytes')
        assert all(x.is_integer() for x in size)
        speed=median(x/float(samples[field,'v4',s]['prove_ms']) for x,s in zip(p,seeds))
        print(f"{field:6} {m:6} {median(p):7.3f} {median(v):6.3f} "
              f"{sorted(v)[ceil(.95*len(v))-1]:6.3f} {median(size)/1024:6.2f} "
              f"{median(series('setup_prove_ms')):7.3f} {speed:6.3f}x")
print('PASS complete balanced grid and positive measurements')
