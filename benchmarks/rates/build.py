"""Instrument first verification and expose automatic and fixed WHIR rates in copies."""
from pathlib import Path
import hashlib, os, sys, argparse, subprocess, shutil, difflib, json

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def compile_drivers(src, dest, vendor, jobs):
    src, dest = src.resolve(), dest.resolve()
    if dest.exists():
        raise FileExistsError(f'Use a fresh working directory: {dest}')
    for l in (src / "SHA256SUMS").read_text().splitlines():
        h,n=l.split("  ",1)
        if sha(src/n) != h:
            raise RuntimeError(n)
    (dest / 'bin').mkdir(exist_ok=True, parents=True)
    def change(name, replacements):
        path = dest / name
        before = path.read_text(encoding="utf8")
        after=before
        for a,b in replacements:
            if after.count(a)!=1:
                raise RuntimeError((name,a,after.count(a)))
            after=after.replace(a,b)
        path.write_bytes(after.encode('utf8'))
        return ''.join(difflib.unified_diff(before.splitlines(True),after.splitlines(True),'a/'+name,'b/'+name))
    for crate in ("base","p1","p3sha"):
        shutil.copytree(src/crate, dest/crate, dirs_exist_ok=True, ignore=shutil.ignore_patterns('target'))
    patch = ''
    for name in ("base/src/bin/rational.rs","p1/src/bin/p1.rs"):
        patch += change(name,[
            ("let verify = affinity::serial(|| {\n        let start = Instant::now();\n        for _ in 0..reps {",
             "let (first_verify_ns, all_verify_ns) = affinity::serial(|| {\n        let mut first_verify_ns = 0;\n        let start = Instant::now();\n        for j in 0..reps {"),
            ('"honest opening"\n            )\n        }\n        start.elapsed().as_nanos() / reps as u128\n    });',
             '"honest opening"\n            );\n            if j == 0 {\n                first_verify_ns = start.elapsed().as_nanos();\n            }\n        }\n        (first_verify_ns, start.elapsed().as_nanos())\n    });\n    let verify = all_verify_ns / reps as u128;\n    println!("first_verify_ns={first_verify_ns} all_verify_ns={all_verify_ns}");')
        ])
    patch += change('p3sha/src/field_run.rs', [
        ('round_log_inv_rates: vec![],', '''round_log_inv_rates: if flat {
            vec![start; folding_factor.compute_folding_schedule(LOG_N).unwrap().len() - 1]
        } else { vec![] },'''),
        ('let init = Instant::now();', '''let flat = match std::env::var("DUEL_RATES").unwrap().as_str() {
        "auto" => false, "flat" => true, _ => panic!("rate schedule")
    };
    let init = Instant::now();'''),
        ('let evidence = pcs', '''let rates: Vec<_> = pcs.round_parameters().iter().map(|r| r.log_inv_rate).collect();
    println!("flat={flat} rates={rates:?}");
    let evidence = pcs'''),
        ("let (first_verify_ns, verify_ns) = crate::affinity::serial(|| {","let (first_verify_ns, all_verify_ns) = crate::affinity::serial(|| {"),
        ("let verify_ns = start_verify.elapsed().as_nanos() / REPS;\n        (first_verify_ns, verify_ns)\n    });",
         'let all_verify_ns = start_verify.elapsed().as_nanos();\n        (first_verify_ns, all_verify_ns)\n    });\n    let verify_ns = all_verify_ns / REPS;\n    println!("all_verify_ns={all_verify_ns}");')
    ])
    (dest/'timers.patch').write_bytes(patch.encode('utf8'))
    if vendor:
        conf=(vendor/'.cargo/config.toml').read_text().replace('directory = "vendor"','directory = '+json.dumps((vendor/'vendor').resolve().as_posix(),ensure_ascii=False))
        (dest/'.cargo').mkdir(exist_ok=True)
        (dest/'.cargo/config.toml').write_bytes(conf.encode('utf8'))
    ext='.exe' if os.name=='nt' else ''
    env={k:v for k,v in os.environ.items() if k not in ("CARGO_ENCODED_RUSTFLAGS","CARGO_TARGET_DIR","CARGO_BUILD_TARGET")}
    env.update(RUSTFLAGS='-C target-cpu=native',CARGO_PROFILE_RELEASE_LTO='thin',CARGO_BUILD_JOBS=str(jobs))
    for crate,binary,fields in [('p3sha','p3-whir-sha',['both']),('base','rational',['koala','baby']),('p1','p1',['koala','baby'])]:
        for field in fields:
            cmd=['cargo','build','--manifest-path',crate+'/Cargo.toml','--bin',binary,'--release','--locked','--target-dir','target']
            if vendor:cmd.append('--offline')
            if field=='baby':cmd+=['--features','baby']
            print(' '.join(cmd),flush=True)
            subprocess.run(cmd,cwd=dest,env=env,check=True)
            out='sha' if crate=='p3sha' else ('v4' if crate=='base' else 'p1')+'_'+field
            shutil.copyfile(dest/('target/release/'+binary+ext),dest/('bin/'+out+ext))
            (dest/('bin/'+out+ext)).chmod(0o755)
    print("PASS",sha(dest/'timers.patch'))

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('src',type=Path)
    a.add_argument('work',type=Path)
    a.add_argument('--vendor',type=Path)
    a.add_argument('--jobs',type=int,default=6)
    p=a.parse_args()
    compile_drivers(p.src,p.work,p.vendor,p.jobs)