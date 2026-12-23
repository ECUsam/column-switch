"""Recheck the switch algebra in isolation with prebuilt pinned dependencies."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = ("SwitchHead", "SwitchBatch", "SwitchRound", "RationalLink",
           "TailSections", "TailBinding", "TailDirect", "Audit")
TRUSTED = {"propext", "Quot.sound", "Classical.choice"}


def run(args, directory, env=None):
    p = subprocess.run(args, cwd=directory, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True, encoding="utf-8")
    if p.returncode:
        raise SystemExit(p.stdout)
    return p.stdout.strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, default=ROOT / ".lake" / "packages")
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    lean = str(Path(args.lean).resolve()) if Path(args.lean).is_file() else args.lean
    version = run([lean, "--version"], ROOT)
    if "version 4.36.0," not in version:
        raise SystemExit("Expected Lean 4.36.0. Got " + version)
    print(version, flush=True)
    deps = []
    lock = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf8"))
    for dep in lock["packages"]:
        p = args.packages.resolve() / dep["name"]
        if run(["git", "rev-parse", "HEAD"], p) != dep["rev"]:
            raise SystemExit("Revision mismatch for " + dep["name"])
        deps.append(str(p / ".lake" / "build" / "lib" / "lean"))
        print(dep["name"], dep["rev"])
    declared = set()
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        paths = os.pathsep.join([tmp, *deps])
        env = dict(os.environ, LEAN_PATH=paths)
        for name in MODULES:
            filename = name + ".lean"
            src = ROOT / filename
            script = src.read_text(encoding="utf8")
            if re.search(r"\b(?:axiom|sorry|admit|native_decide)\b", script):
                raise SystemExit("Unexpected proof escape in " + filename)
            if name != "Audit":
                ns = re.search(r"^namespace (\S+)$", script, re.M)[1]
                for thm in re.findall(r"^theorem (\S+)", script, re.M):
                    declared.add(ns + "." + thm)
            digest = hashlib.sha256(script.encode()).hexdigest()
            print("sha256 (LF)", filename, digest, flush=True)
            shutil.copyfile(src, Path(tmp) / filename)
            output = run([lean, "-DwarningAsError=true", "-j2", "-o", name + ".olean",
                          filename], tmp, env)
            if name != "Audit" and output:
                raise SystemExit(output)
        print(output)
        checked = set()
        for line in output.splitlines():
            m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|"
                             r"depends on axioms: \[([^]]*)\])", line)
            if not m or m[1] in checked:
                raise SystemExit("Unexpected audit output: " + line)
            used = set(m[2].split(", ")) if m[2] else set()
            if not used <= TRUSTED:
                raise SystemExit("Unexpected axiom for " + m[1])
            checked.add(m[1])
        if declared != checked:
            raise SystemExit("Missing or stale audit declarations: " + str(declared ^ checked))
        print(f"PASS {len(checked)} theorem declarations in {len(MODULES)-1} modules")


if __name__ == "__main__":
    main()
