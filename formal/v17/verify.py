"""Offline Lean recheck. No network, cache changes, or generated sources in the project."""
import argparse, hashlib, json, os, re, subprocess, tempfile
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import tomllib

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument('--packages', type=Path, help="existing directory of prebuilt Lake packages")
parser.add_argument('--jobs', type=int, default=3, help='simultaneous Lean processes')
parser.add_argument('--threads', type=int, default=3, help='worker threads per Lean process')
parser.add_argument('--part', choices=('all','section4','appendix','fitting','ranks-prefix','direction','streams','budget','oracle','permutation','framing','sampling','theorem','proof','transfer','lists','moments','finite','tensor','original','construction','joint','exposure','rejection','revision7','revision8','record','opening','journal','visit','decode','frozen','revision9','controller','runtime','receipts','treelimit','revision10','writes','claim','cursor','revision11','online','adaptive','revision12','mother','hybrid','v17','v17-projection','v17-entropy','v17-core','v17-cost','v16','v16-p0','v16-p1','v16-p2','soundoff','recovery','revision14','hybrid-light','head14','cold14','core14','revision13'), default='all')
parser.add_argument('--compare', action='store_true', help='compare the enabled exact rational certificates with Python')
parser.add_argument('--plan', action='store_true', help='validate module graph without running Lean')
args = parser.parse_args()
if min(args.jobs,args.threads) < 1: parser.error('jobs and threads must be positive')
cfg = tomllib.loads((root / "lakefile.toml").read_text("utf8"))
modules = cfg["defaultTargets"]
if modules != [lib["name"] for lib in cfg["lean_lib"] if lib["name"]!="ArkLib"]:
    raise ValueError("Inconsistent module lists")
part = set(["RankGrowth","Affine","Retain","Isolated","Filtration","RowSpan","LowRank","Core","Sharpen","Potential","Prefix","LeafTest","RankFilter","KeyCharges","TwoRanks","PrefixBudget","AdaptivePrefixes"])
fitting = set(modules[modules.index('Eliminate'):modules.index('DirectionPivots')])
current = set(modules[modules.index('DirectionPivots'):modules.index('HonestRun')])
extra = set(modules[modules.index('HonestRun'):modules.index('StageFees')])
oracle=set(modules[modules.index('StageFees'):200])
proof=set(modules[200:305])
construction=set(modules[305:376])
record=set(modules[376:425])
controller=set(modules[425:475])
writes=set(modules[475:510])
online=set(modules[510:528])
mother=set(modules[528:537])
hybrid=set(modules[537:575])
dual=set(modules[575:607])
sixteen=set(modules[607:663])
seventeen=set(modules[663:])
from functools import cache
@cache
def readmod(m):
    return (root/(m+'.lean')).read_text(encoding='utf8')
def closure(roots):
    needed = set(roots)
    work = list(needed)
    while work:
        src = readmod(work.pop())
        for mod in re.findall(r'^import ([\w.]+)',src,re.M):
            if mod in modules and mod not in needed:
                needed.add(mod)
                work.append(mod)
    return needed
check_parts = {'section4':set(modules)-part-fitting-current-extra-oracle-proof-construction-record-controller-writes-online-mother-hybrid-dual-sixteen-seventeen, 'ranks-prefix':part,
               'direction':closure({'Direction', 'CubicLock', 'OldSample', 'Batch28'}),
               'fitting':closure(fitting), 'appendix':closure(part | fitting | current),
               'streams':closure(extra),'budget':closure({'WorkNumbers'}),'oracle':closure(oracle),
               'permutation':closure({'PermBridge','PermPath','PermCells','PermDistance'}),
               'framing':closure({'PadKey'}),'sampling':closure({'LimbRate'}),
               'original':closure({'IdealProfile'}),
               'proof':closure(proof),'transfer':closure({'RawProfile','StreamFramed','KeySampler'}),
               'lists':closure({m for m in proof if m.startswith(('Code','Dense','Triple','Gold','Tail','PairRows'))}),
               'moments':closure({m for m in proof if m.startswith(('Pair','Block')) and m!='PairRows'}),
               'finite':closure({'TensorCover','CodeBounds','DenseList'}),
               'tensor':closure({m for m in proof if m.startswith(('Tensor','Geo')) and m!='TensorProfile'}),
               'construction':closure(construction),
               'joint':closure({m for m in construction if m.startswith('Joint') and m!='JointPaper'}),
               'exposure':closure({m for m in construction if not m.startswith('Joint') and m not in {'StreamPaper','SamplerRead','GeneratedBridge','FramedRates'}}),
               'rejection':closure({'ExposureComplete'}),
               'record':closure(record),
               'opening':closure({m for m in record if m.startswith(('Opening','Head','ReadGraph'))}),
               'journal':closure({m for m in record if m.startswith('Audit')}),
               'visit':closure({m for m in record if m.startswith('Phase')}),
               'decode':closure({'ReadGraphFramesExact'}),
               'frozen':closure({'HeadFrozenFee','HeadFrozenRoot'}),
               'controller':closure(controller),
               'runtime':closure({m for m in controller if m.startswith(('FlowActual','FlowLedger','FlowLanes','FlowIdle','FlowDelivery','FlowDraw','FlowUse'))}),
               'receipts':closure({m for m in controller if m.startswith(('FlowSupply','FlowWrite','FlowNeed','FlowLocal','FlowEmit','FlowInsert','FlowBatch','FlowUse','FlowDelivery'))}),
               'treelimit':closure({m for m in controller if m.startswith('Fuel')}),
               'writes':closure(writes),
               'claim':closure({m for m in writes if m.startswith(('IssueHead','IssueTurn','IssueEnd','IssueMap','IssueRaw'))}),
               'cursor':closure({m for m in writes if m.startswith(('IssueCall','IssueGate','IssueRun','IssueProof','IssueCursor','IssueColors','IssueRoute'))}),
               'online':closure(online),
               'adaptive':closure({'OnlineBound','OnlineTimeline','OnlineFiling','OnlineFork','OnlineBear','OnlineBranch'}),
               'mother':closure(mother),
               'hybrid':closure(hybrid | dual | sixteen | seventeen),
               'v17':closure(seventeen),
               'v17-projection':closure({'V17Index'}),
               'v17-entropy':closure({'V17Entropy'}),
               'v17-core':closure({'V17Index','V17Entropy','V17RowModel','V17Line'}),
               'v17-cost':closure({'V17Cost'}),
               'v16':closure(sixteen),
               'v16-p0':closure({'V16Binding','V16Theorem','V16Sharing','V16SwitchBuild'}),
               'v16-p1':closure({'V16ParseView'}),
               'v16-p2':closure({m for m in sixteen if m.startswith(('V16Rank','V16Tail','V16List','V16ParseZeros'))}),
               'revision14':closure(hybrid),
               'soundoff':closure(dual),
               'recovery':closure({'DualRecover','DualCommon'}),
               'hybrid-light':closure(hybrid - {'HybridArkBridge','HybridArkHistory'}),
               'head14':closure({'HybridArkHistory'}),
               'cold14':closure(hybrid - {'HybridOnline','HybridHistory','HybridDKTFee','HybridArkBridge','HybridArkHistory'}),
               'core14':closure({'Hybrid'}),
               'theorem':closure(seventeen | sixteen | dual | hybrid | mother | online | writes | controller | {'BearAgreement','HeadFrozenFee','HeadFrozenRoot','AuditBookReplay','AuditErase','PhaseDeskOps'}),
               'revision13':closure(mother | online | writes | controller | {'BearAgreement','HeadFrozenFee','HeadFrozenRoot','AuditBookReplay','AuditErase','PhaseDeskOps'}),
               'revision12':closure(online | writes | controller | {'BearAgreement','HeadFrozenFee','HeadFrozenRoot','AuditBookReplay','AuditErase','PhaseDeskOps'}),
               'revision11':closure(writes | controller | {'BearAgreement','HeadFrozenFee','HeadFrozenRoot','AuditBookReplay','AuditErase','PhaseDeskOps'}),
               'revision10':closure(controller | {'BearAgreement','HeadFrozenFee','HeadFrozenRoot','AuditBookReplay','AuditErase','PhaseDeskOps'}),
               'revision9':closure({'BearAgreement','HeadFrozenFee','HeadFrozenRoot','AuditBookReplay','AuditErase','PhaseDeskOps'}),
               'revision8':closure({'FramedRates','StreamPaper','GeneratedSchedule','JointPaper','GeneratedRates','JointBare','JointWire','KeySampler'}),
               'revision7':closure({'TensorProfile','RawProfile','FramedProfile','BlockPaper','GeoPaper','KeySampler'}),'all':set(modules)}
modules = [m for m in modules if m in check_parts[args.part]]
if args.compare and not {'AppendixA3','WorkNumbers'}.intersection(modules):
    parser.error('--compare requires a part containing AppendixA3 or WorkNumbers')
from ark_replay import TOP, collect, compile_ark
upstream = collect(root) if 'HybridArkBridge' in modules else {}
if args.plan:
    known = set()
    for m in modules:
        body = (root/(m+'.lean')).read_text('utf8')
        need = set(re.findall(r'^import ([\w.]+)',body,re.M))
        local = {x for x in need if not x.startswith('Mathlib.') and x not in upstream}
        if local-set(modules): raise ValueError((m,local-set(modules)))
        known.add(m)
    print('PLAN',args.part,len(known),'CST2 modules,',len(upstream),'ArkLib modules')
    raise SystemExit
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
env = dict(os.environ)
env['ELAN_TOOLCHAIN'] = (root/'lean-toolchain').read_text('utf8').strip()
def check(ok, msg):
    if not ok: raise RuntimeError(msg)
def command(cmd):
    return subprocess.check_output(cmd, cwd=root, env=env, text=True, encoding='utf8').strip()
ver = command(['lean','--version'])
check('version 4.36.0,' in ver, ver)
print(ver,flush=True)
print('Part', args.part, flush=True)
print('Strict verification with',args.jobs,'jobs of',args.threads,'threads each',flush=True)
deps = []
if args.packages:
    pkg = args.packages.resolve()
    locks = json.loads((root/'versions.json').read_text(encoding='utf8'))
    for name, sha in locks.items():
        base = pkg/name
        actual = command(['git','-C',str(base),'rev-parse','HEAD'])
        check(actual==sha, 'unexpected dependency '+name+' @ '+actual)
        lib = base/'.lake/build/lib/lean'
        # Some pinned Lake tools (e.g., Cli) need no compiled interface for
        # these imports. Lean checks all modules actually used by the sources.
        if lib.is_dir(): deps.append(str(lib))
        print(name,sha,flush=True)
else:
    check(env.get('LEAN_PATH'), 'run with lake env or pass --packages')
    deps.append(env['LEAN_PATH'])


def source(mod):
    src = (root/(mod+'.lean')).read_bytes()
    digest = hashlib.sha256(src).hexdigest()
    text = src.decode('utf8')
    if mod=='Projection':
        check(digest=='129042077237b054507f6a73aab93d40c8df40403648365edf92461f2fdfc5ba','original file changed')
    check(not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', text),
          'check placeholder or axiom in '+mod)
    namespace = re.search(r'^namespace (CST2[\w.]*)',text,re.M)[1]
    if mod=='ExposureRule': namespace='CST2.ExposureRule'
    names = re.findall(r"^(?:@\[simp\] |private )?(?:theorem|lemma)\s+([\w.']+)",text,re.M)
    check(names and len(names)==len(set(names)), 'check declaration list '+mod)
    targets = [namespace+'.'+name for name in names]
    for target in targets:
        tag = '#print axioms '+target
        if tag not in text.splitlines(): text+='\n'+tag+'\n'
    imports = set(re.findall(r'^import ([\w.]+)',text,re.M))
    local = {x for x in imports if not x.startswith('Mathlib.') and x not in upstream}
    check(local <= set(modules), 'unexpected imports: '+str(local-set(modules)))
    return text, digest, targets, local

def build(mod):
    text,digest,targets,_ = sources[mod]
    (d/(mod+'.lean')).write_text(text, encoding='utf8', newline='\n')
    cmd = ['lean','-j',str(args.threads),'-DwarningAsError=true','-o',mod+'.olean',mod+'.lean']
    r = subprocess.run(cmd,cwd=d,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                       text=True,encoding='utf8')
    check(r.returncode==0, mod+' failed\n'+r.stdout)
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", r.stdout)
    reports += [(th,'') for th in re.findall(r"'([^']+)' does not depend on any axioms", r.stdout)]
    check(len(reports)==len(targets),mod+' incomplete dependency report\n'+r.stdout)
    for th,ax in reports:
        target = re.sub(r'^_private\.[^.]+\.\d+\.','',th)
        check(target in targets,mod+' unexpected theorem '+th)
        check(set(a.strip() for a in ax.split(',') if a.strip())<=allowed, th+' has extra dependencies')
    for target in targets:
        check(any(x==target or x.endswith('.'+target) for x,_ in reports),'missing check '+target)
    return '\n'+mod+'.lean '+digest+'\n'+r.stdout.strip()+'\nPASS '+mod+' '+str(len(targets))

sources = {m:source(m) for m in modules}
with tempfile.TemporaryDirectory(prefix='cst2proof-') as tmp:
    d=Path(tmp)
    env['LEAN_PATH']=os.pathsep.join([str(d)]+deps)
    if upstream:
        compile_ark(upstream,d,env,args.jobs,args.threads)
    waiting=list(modules)
    done=set()
    active={}
    results={}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while waiting or active:
            ready=[m for m in waiting if sources[m][3]<=done]
            for m in ready[:args.jobs-len(active)]:
                waiting.remove(m)
                active[pool.submit(build,m)]=m
            check(active,'cyclic imports')
            for f in wait(active,return_when=FIRST_COMPLETED).done:
                m=active.pop(f)
                results[m]=f.result()
                done.add(m)
                print(results[m],flush=True)
    check(all(hashlib.sha256((root/(m+'.lean')).read_bytes()).hexdigest()==sources[m][1]
              for m in modules),'sources changed during verification')
    if args.compare and 'WorkNumbers' in modules:
        from compare_work import compare as compare_rates
        compare_rates(env)
    if args.compare and 'AppendixA3' in modules:
        from check_fit import compare
        compare(env)
        if 'VerifiedAppendix' in modules:
            from check_direction import compare as compare_power
            compare_power(env)
print('PASS',len(modules),'modules,',sum(len(x[2]) for x in sources.values()),'theorems')
