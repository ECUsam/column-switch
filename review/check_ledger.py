"""Check WorkLedger.lean with Lean 4.36.0 and the same deps as formal/switch."""
import argparse,hashlib,json,os,pathlib,re,subprocess
here=pathlib.Path(__file__).resolve().parent
switch=here.parent/"formal/switch"
if not __debug__:raise SystemExit("Enable assertions.")
opt=argparse.ArgumentParser()
opt.add_argument('--lean',default='lean')
opt.add_argument('--packages',type=pathlib.Path,default=switch/'.lake/packages')
args=opt.parse_args()
def run(path,cmd,env=None):
    c=subprocess.run(cmd,cwd=path,env=env,stdout=subprocess.PIPE,
                     stderr=subprocess.STDOUT,encoding="utf-8")
    if c.returncode:raise SystemExit(c.stdout)
    return c.stdout.strip()
version=run(switch,[args.lean,"--version"])
assert "version 4.36.0," in version
print(version)
deps=[]
for row in json.loads((switch/"lake-manifest.json").read_text(encoding="utf-8"))["packages"]:
    directory=args.packages.resolve()/row["name"]
    assert run(directory,["git","rev-parse","HEAD"])==row["rev"]
    deps.append(str(directory/".lake/build/lib/lean"))
s=(here/"WorkLedger.lean").read_text(encoding="utf-8")
assert not re.search(r'\b(axiom|sorry|admit|native_decide)\b',s)
audit=(here/'work-audit.txt').read_text(encoding='utf8')
assert hashlib.sha256(s.encode('utf8')).hexdigest() in audit
env=dict(os.environ,LEAN_PATH=os.pathsep.join(deps))
output=run(switch,[args.lean,'-j2','-DwarningAsError=true',str(here/'WorkLedger.lean')],env)
expected=[x for x in audit.splitlines() if x.startswith("'RationalSwitch.WorkLedger.")]
assert len(expected)==4 and output.splitlines()==expected and 'sorryAx' not in output
print(output)
print("PASS 4 pathwise arithmetic declarations")
