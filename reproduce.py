"""Check the paper release and replay its archived evidence with Python 3.12."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
PAPER = ROOT / "paper"
REV3 = PAPER / "Column_Switch_Hybrid_Rev3.zip"
MANIFEST = "7d952f3e659603a928afa7d5dd03db377f2e26bbedfdb8a56d40486fcf998a0a"
OLD = ROOT / "archive" / "rev2"


def verify_manifest(manifest, expected, resolve):
    raw = manifest.read_bytes()
    if sha256(raw).hexdigest() != expected:
        raise SystemExit(f"Unexpected manifest {manifest.name}")
    lines = raw.decode("ascii").splitlines()
    for line in lines:
        digest, name = line.split("  ", 1)
        path = resolve(name)
        if not path.is_file() or sha256(path.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Missing or modified file {path.relative_to(ROOT)}")
    return len(lines)


def original_path(name):
    """Locate a file in the original Rev2 manifest after the directory move."""
    if name.startswith("wide/"):
        return ROOT / "hybrid" / name
    if name.startswith("CST2_Lean_V17."):
        return ROOT / "formal" / "evidence" / name
    if name in ("Column_Switch_Linux_Pareto.png", "linux_frontier.csv", "Tokyo.zip"):
        return ROOT / "benchmarks" / name
    return OLD / name


def check_files():
    count = verify_manifest(ROOT / "SHA256SUMS", MANIFEST, ROOT.joinpath)
    historical = verify_manifest(
        OLD / "SHA256SUMS",
        "8673253dadbd5b4417d26161de7db837e06e694f04a3ac2fec72266fd1292366",
        original_path,
    )
    print(f"Verified {count} release files and all {historical} Rev2 manifest entries.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify checksums only")
    args = parser.parse_args()
    check_files()
    if args.check:
        return
    # The archived checker regenerates historical files in a scratch directory.
    with TemporaryDirectory(prefix="column-switch-") as work:
        with ZipFile(REV3) as release:
            release.extractall(work)
        subprocess.run(
            [sys.executable, "-I", "-B", "-X", "utf8", "verify_release.py"],
            cwd=work, check=True,
        )


if __name__ == "__main__":
    main()
