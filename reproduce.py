"""Replay the published Rational Switch data. Use --lean to rebuild the proof."""
import argparse
import csv
import hashlib
import re
import subprocess
import sys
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


def run(*cmd, cwd):
    result = subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE,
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


def lean():
    run("lake", "build", "Audit", cwd=PROOF)
    output = run("lake", "env", "lean", "-DwarningAsError=true", "Audit.lean", cwd=PROOF)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    expected = re.findall(r"^#print axioms (\S+)$",
                          (PROOF / "Audit.lean").read_text(encoding="utf-8"), re.M)
    if len(set(expected)) != len(expected) or "RationalSwitch.Realized.theorem51" not in expected:
        raise ValueError("Unexpected audit list")
    for name, line in zip(expected, output.splitlines(), strict=True):
        match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", line)
        if not match or match[1] != name:
            raise ValueError(f"Expected {name}, got {line}")
        if match[2] and not set(match[2].split(", ")) <= allowed:
            raise ValueError(line)
    print(f"PASS {len(expected)} Lean axiom reports")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="build Audit and check its axiom reports")
    args = parser.parse_args()
    replay()
    if args.lean:
        lean()
