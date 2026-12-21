"""Verify the Hybrid release, then replay its saved measurements and certificates."""

import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

HYBRID = Path(__file__).resolve().parent / "hybrid"
MANIFEST = "8673253dadbd5b4417d26161de7db837e06e694f04a3ac2fec72266fd1292366"
ARCHIVE = "Column_Switch_Hybrid_Rev2.zip"


def check_release():
    manifest = (HYBRID / "SHA256SUMS").read_bytes()
    if sha256(manifest).hexdigest() != MANIFEST:
        raise SystemExit("Unexpected hybrid/SHA256SUMS for the pinned Rev2 release.")
    entries = manifest.decode("ascii").splitlines()
    for line in entries:
        digest, name = line.split("  ", 1)
        path = HYBRID / name
        if not path.is_file() or sha256(path.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Missing or modified release file {name}")
    print(f"Verified {len(entries)} files in hybrid/", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check release hashes only")
    args = parser.parse_args()
    check_release()
    if args.check:
        return
    # The original checker uses relative paths and rebuilds historical outputs.
    # Keep its work separate from the checkout and frozen evidence.
    with TemporaryDirectory(prefix="column-switch-") as work:
        with ZipFile(HYBRID / ARCHIVE) as release:
            release.extractall(work)
        subprocess.run(
            [sys.executable, "-I", "-B", "-X", "utf8", "verify_release.py"],
            cwd=work,
            check=True,
        )


if __name__ == "__main__":
    main()
