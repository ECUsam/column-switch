"""Fast source, hash, theorem index, and historical evidence consistency check.
This is an offline inspection. Use verify.py for actual Lean elaboration.
"""
from pathlib import Path
import hashlib, re, tomllib
from ark_replay import collect

root=Path(__file__).resolve().parent
def require(test,why):
    if not test: raise ValueError(why)
def digest(b): return hashlib.sha256(b).hexdigest()
def text(n): return (root/n).read_text('utf8')
def read_reports(t):
    pairs=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",t)
    pairs+=[(x,'') for x in re.findall(r"'([^']+)' does not depend on any axioms",t)]
    return [(re.sub(r'^_private\.[^.]+\.\d+\.','',name),s) for name,s in pairs]
def main():
    sums={}
    for row in text('SHA256SUMS').splitlines():
        sha,n=row.split('  ',1)
        require(n not in sums and not Path(n).is_absolute() and '..' not in Path(n).parts,n)
        sums[n]=sha
        require(digest((root/n).read_bytes())==sha,'checksum '+n)
    mods=tomllib.loads(text('lakefile.toml'))['defaultTargets']
    require(len(set(mods))==len(mods)==722,'module inventory')
    require(set(root.glob('*.lean'))=={root/(m+'.lean') for m in mods},'unexpected project Lean sources')
    up=collect(root)
    require(len(up)==146,'upstream count')
    for p,b,_ in up.values(): require(sums.get(p.as_posix())==digest(b),str(p))
    index={}
    lines={m+'.lean':text(m+'.lean').splitlines() for m in mods}
    for row in text('theorems.tsv').splitlines()[1:]:
        n,i,name,ax=row.split('\t')
        line=lines[n][int(i)-1]
        d=re.search(r"(?:theorem|lemma)\s+([\w.']+)",line)
        require(d and name.endswith('.'+d[1]), 'index '+name+' '+line)
        require(name not in index,'duplicate '+name)
        require(set(ax.split(', '))<={'','propext','Quot.sound','Classical.choice'},'axioms '+name)
        index[name]=(n,ax)
    require(len(index)==3285,'index size')
    require(set(n for n,_ in index.values())==set(lines),'module coverage')
    fresh={n:a for n,(m,a) in index.items() if m.startswith('Hybrid')}
    reports=read_reports(text('v14-axioms.log'))
    require(len(reports)==len(fresh)==193 and dict(reports)==fresh,'new axiom reports')
    new={n:a for n,(m,a) in index.items() if m.startswith('Dual')}
    more=read_reports(text('v15-axioms.log'))
    require(len(more)==len(new)==153 and dict(more)==new,'V15 reports')
    current={n:a for n,(m,a) in index.items() if m.startswith('V16')}
    extra=read_reports(text('v16-axioms.log'))
    require(len(extra)==len(current)==198 and dict(extra)==current,'V16 reports')
    final={n:a for n,(m,a) in index.items() if m.startswith('V17')}
    end=read_reports(text('v17-axioms.log'))
    require(len(end)==len(final)==228 and dict(end)==final,'V17 reports')
    freeze=__import__('json').loads(text('FREEZE.json'))
    aggregate=''.join(sums[n]+'  '+n+'\n' for n in sorted(sums) if n.endswith('.lean'))
    require(digest(aggregate.encode())==freeze['lean_tree_sha256'],'frozen source tree')
    require(freeze['project_modules']==len(mods) and freeze['indexed_results']==len(index),'frozen inventory')
    cold=text('cold17.log')
    files=dict(re.findall(r'^([A-Za-z0-9_]+\.lean) ([a-f0-9]{64})$',cold,re.M))
    require(len(files)==freeze['fresh_core_modules']==76,'cold core inventory')
    require(all(sums.get(f)==h for f,h in files.items()),'cold core input hashes')
    require(set(read_reports(cold))=={(n,a) for n,(m,a) in index.items() if m in files},'cold core reports')
    require(cold.rstrip().endswith(f'PASS 76 modules, {len(read_reports(cold))} theorems'),'cold core summary')
    sig=text('audit/signatures17.txt')
    for ns in ('V17Final','V17Frozen'):
        for entry in ('paper','indexed'):
            name='CST2.'+ns+'.'+entry
            result=re.search(r'^'+re.escape(name)+r' [^\n]+(?:\n +[^\n]+)*',sig,re.M)
            require(result is not None,name+' signature')
            block=result[0]
            require('V16ListWords.cost' not in block and 'scores' not in block,name+' residual')
            require('843751' in block and 'Result.bad' in block and 'WorkBudget.K' in block,name+' target')
            if ns=='V17Frozen':
                require('V17Register.Source' in block and 'V16Concrete.connections' not in block,name+' source')
    logs=read_reports(text('lean-check.log'))
    require(set(logs)=={(n,a) for n,(_,a) in index.items()},'cumulative axiom reports')
    replay=set()
    for log,count in [('cold14.log',132),('extra14.log',24),('strict15.log',32),('strict16.log',56),('strict17.log',59)]:
        s=text(log)
        files=dict(re.findall(r'^([A-Za-z0-9_]+\.lean) ([a-f0-9]{64})$',s,re.M))
        require(len(files)==count and not replay.intersection(files),log+' modules')
        require(all(sums.get(f)==h for f,h in files.items()),log+' hashes')
        checks=read_reports(s)
        require(set(checks)=={(n,a) for n,(m,a) in index.items() if m in files},log+' reports')
        require(s.rstrip().endswith(f'PASS {count} modules, {len(checks)} theorems'),log+' end')
        replay.update(files)
    require({m+'.lean' for m in mods[537:]}<=replay,'missing new modules')
    print('PASS',len(sums),'file digests,',len(index),'CST2 entries,',len(final),'V17 reports,',len(replay),'V14-V17 modules with build reports,',len(up),'upstream sources')
    print('This checks recorded evidence. Run verify.py for a fresh Lean build.')
if __name__=='__main__':main()
