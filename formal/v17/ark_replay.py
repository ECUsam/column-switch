"""Rebuild the bundled, unchanged ArkLib dependency closure in isolation."""
from pathlib import Path
import re, subprocess, hashlib
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

TOP = 'ArkLib.Data.CodingTheory.HiddenDerivative.Interpolation.FirstOrder.ListBound'

def collect(root):
    files = {}
    def visit(name):
        if name in files:
            return
        p = Path(*name.split('.')).with_suffix('.lean')
        data = (root/p).read_bytes()
        imports = set(re.findall(
            r'^[ \t]*(?:(?:public|meta|private|protected|all)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)',
            data.decode('utf8'), re.M))
        deps = {m for m in imports if m.startswith('ArkLib.')}
        files[name] = (p, data, deps)
        for m in sorted(deps):
            visit(m)
    visit(TOP)
    if {x[0] for x in files.values()} != {p.relative_to(root) for p in (root/'ArkLib').rglob('*.lean')}:
        raise ValueError('Unexpected vendored module set')
    return files

def compile_ark(files, d, env, jobs, threads):
    def build_one(name):
        p, data, _ = files[name]
        (d/p).parent.mkdir(exist_ok=True, parents=True)
        (d/p).write_bytes(data)
        cmd = ['lean','-j',str(threads),'-o',str(p.with_suffix('.olean')),str(p)]
        q = subprocess.run(cmd,cwd=d,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                           text=True,encoding='utf8')
        if q.returncode:
            raise RuntimeError(name+' failed\n'+q.stdout)
        return hashlib.sha256(data).hexdigest()
    pending, done, tasks = set(files), set(), {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or tasks:
            ready = sorted(m for m in pending if files[m][2] <= done)
            for name in ready[:jobs-len(tasks)]:
                pending.remove(name)
                tasks[pool.submit(build_one, name)] = name
            if not tasks:
                raise ValueError('cyclic upstream imports')
            for f in wait(tasks,return_when=FIRST_COMPLETED).done:
                name = tasks.pop(f)
                print('UPSTREAM',name,f.result(),flush=True)
                done.add(name)
    print('Verified ArkLib modules',len(done),flush=True)
