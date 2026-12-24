"""Verify the distributed files and replay the checks shipped with the main text."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
MANIFEST = "28210f49738f1c9358eb9c41272684002684158fe82f0e6549a044876f146f09"


def verify(path, expected):
    raw = path.read_bytes()
    if sha256(raw).hexdigest() != expected:
        raise SystemExit(f"Unexpected digest for {path.relative_to(ROOT)}")
    checks = {}
    for row in raw.decode("utf-8").splitlines():
        digest, name = row.split("  ", 1)
        file = path.parent / name
        if sha256(file.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Unexpected file contents for {file.relative_to(ROOT)}")
        checks[name] = digest
    return checks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify checksums only")
    args = parser.parse_args()
    files = verify(ROOT / "SHA256SUMS", MANIFEST)
    index = "formal/v17/SHA256SUMS"
    frozen = verify(ROOT / index, files[index])
    print(f"Verified {len(files)} release entries and {len(frozen)} Lean distribution entries.", flush=True)
    verify(ROOT / 'benchmarks/cst2-linux/SHA256SUMS', files['benchmarks/cst2-linux/SHA256SUMS'])
    if args.check:
        return
    for directory, command in (
        ("formal/v17", ["evidence17.py"]),
        ("hybrid/checks", ["hybrid_security.py"]),
        ("benchmarks", ["replay.py"]),
        ("tutorial", ["-m", "unittest"]),
        ("tutorial", ["run.py", "--compare"]),
        ('benchmarks/windows', ['audit.py']),
        ('benchmarks/tokyo', ['audit.py']),
        ('benchmarks/tokyo', ['paired_figure.py']),
        ('benchmarks/certificates/v4', ['security.py', '--all']),
        ('benchmarks/certificates/p1', ['audit.py']),
        ('review', ['check.py']),
    ):
        subprocess.run(
            [sys.executable, "-B", "-X", "utf8", *command],
            cwd=ROOT / directory, check=True,
        )
    print("PASS saved evidence, Hybrid arithmetic, paired Linux measurements, tutorial, paired trials and v4/P1 certificates")


if __name__ == "__main__":
    main()
