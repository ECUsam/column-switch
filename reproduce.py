"""Replay the public Rational Switch evidence. Optionally rebuild the Lean audit or two Rust test vectors."""
import argparse
import csv
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BENCH = ROOT / "benchmarks"
PROOF = ROOT / "formal/rational"


def verify_manifest(root):
    rows = (root / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    for line in rows:
        digest, name = line.split("  ", 1)
        if hashlib.sha256((root / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Checksum mismatch in {name}")
    print(f"PASS {len(rows)} checksums in {root.relative_to(ROOT)}")


def run(*cmd, cwd, env=None):
    result = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding="utf-8")
    if result.returncode or "PANIC at" in result.stdout:
        raise RuntimeError(result.stdout[-2400:])
    return result.stdout


def replay():
    verify_manifest(ROOT)
    verify_manifest(BENCH / "cst2-linux")

    def check(name, *args):
        file = BENCH / name
        out = run(sys.executable, "-B", "-X", "utf8", file.name, *args, cwd=file.parent)
        print("PASS", name, *args)
        return out

    check("certificates/v4/security.py", "--all")
    check("certificates/v4/head_check.py")
    check("certificates/p1/audit.py")
    expected = (BENCH / "certificates/v4/bounds.csv").read_text(encoding="utf-8")
    if check("certificates/v4/independent.py") != expected:
        raise ValueError("Independent parameter bounds disagree")

    print(check("tokyo/audit.py").strip())
    check("tokyo/paired_figure.py")

    def sizes(name):
        with (BENCH / name).open(encoding="utf-8", newline="") as f:
            return {(r["field"], r["seed"], r["method"]): int(r["proof_bytes"])
                    for r in csv.DictReader(f) if r["method"] in {"v4", "hybrid", "eaa", "taylor"}}

    reference = sizes("cst2-linux/reference.csv")
    if len(reference) != 384 or reference != sizes("tokyo/raw.csv"):
        raise ValueError("Proof lengths differ from the reference run")
    print("PASS 384 matched proof lengths")


def first_check():
    first = BENCH / "first"
    panel = first / "local"
    meta = json.loads((panel / "environment.json").read_text(encoding="utf-8"))
    if hashlib.sha256((first / "timers.patch").read_bytes()).hexdigest() != meta["patch_sha256"]:
        raise ValueError("Timestamp instrumentation differs from the recorded patch")
    with tempfile.TemporaryDirectory() as tmp:
        output = run(sys.executable, "-B", "-X", "utf8", "analyze.py", "--numeric",
                     panel, BENCH / "cst2-linux", tmp, cwd=first)
        print(output.strip().splitlines()[-1])
        for name in ("summary.csv", "paired.csv", "profiles.csv"):
            if (first / name).read_text(encoding="utf-8") != (Path(tmp) / name).read_text(encoding="utf-8"):
                raise ValueError(f"First-call replay differs in {name}")
    print("PASS first-call summaries, paired comparisons and WHIR profiles")


def rust():
    source = BENCH / "cst2-linux"
    with (source / "reference.csv").open(encoding="utf-8", newline="") as f:
        reference = {r["field"]: r for r in csv.DictReader(f)
                     if r["method"] == "v4" and r["seed"] == "72100"}
    env = {k: v for k, v in os.environ.items() if not k.startswith(
        ("CS_", "CST_VERIFY_CPU", "DUEL_", "COL_", "WHIR_", "ROW_TRACE", "P1_"))}
    env.update(RAYON_NUM_THREADS="8", COL_HASH="sha256")
    for field, features in (("koala", []), ("baby", ["--features", "baby"])):
        print(f"Building Standard for {field}", flush=True)
        output = run("cargo", "run", "--release", "--locked", "--bin", "rational",
                     *features, "--", "rational", "72100", "21", "random", cwd=source / "base", env=env)
        values = dict(re.findall(r"\b(\w+)=([^\s]+)", output))
        ref = reference[field]
        expected = dict(field=field.capitalize() + "Bear", seed=ref["seed"], config="standard",
                        public_value=ref["public_value"], edge=ref["edge"], wire_bits="31",
                        total_bytes=ref["proof_bytes"], proof_hash=ref["proof_hash"],
                        max_bytes="80901", tamper="rejected", verify_reps="21", random="true")
        for key, value in expected.items():
            if values.get(key) != value:
                raise ValueError(f"{field} {key}: expected {value}, got {values.get(key)}")
        print(f"PASS {field} proof digest, {ref['proof_bytes']} bytes and tamper rejection")


def check_reports(output):
    names = re.findall(r"^#print axioms (\S+)$",
                       (PROOF / "Audit.lean").read_text(encoding="utf-8"), re.M)
    if len(names) != 736 or len(set(names)) != 736 or "RationalSwitch.Paper.experiment" not in names:
        raise ValueError("Unexpected audit list")
    reports = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                         output, re.S)
    if [name for name, _ in reports] != names:
        raise ValueError("Audit output is missing or out of order")
    axioms = {x.strip() for _, group in reports for x in group.split(",") if x.strip()}
    if not axioms <= {"propext", "Classical.choice", "Quot.sound"}:
        raise ValueError(f"Unexpected axioms in {sorted(axioms)}")
    return len(names)


def lean():
    print("Building the formalization with Lake", flush=True)
    run("lake", "build", "Audit", cwd=PROOF)
    output = run("lake", "env", "lean", "-Dexponentiation.threshold=2048",
                 "-DwarningAsError=true", "Audit.lean", cwd=PROOF)
    print("PASS", check_reports(output), "fresh axiom reports")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="build Audit and check fresh axiom reports")
    parser.add_argument("--rust", action="store_true", help="regenerate one Standard proof per field")
    args = parser.parse_args()
    replay()
    first_check()
    print(run(sys.executable, "-B", "-X", "utf8", "compare.py", cwd=BENCH).strip())
    print("Rev. 11.2, Windows, automatic and fixed rates, 36 seeds per field")
    print(run(sys.executable, "-B", "-X", "utf8", "audit.py", cwd=BENCH / "rates").strip())
    print("PASS", check_reports((PROOF / "axioms.txt").read_text(encoding="utf-8")),
          "archived axiom reports")
    if args.rust:
        rust()
    if args.lean:
        lean()
