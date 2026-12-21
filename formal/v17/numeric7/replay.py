"""Portable replay of the archived integer and rational checks for nine profiles."""
import argparse
import hashlib
import subprocess
import sys
import zipfile
from pathlib import Path

BASE = Path(__file__).resolve().parent
MANIFEST = "b07dc7f8326b07bcf6e5a8fe3cc1f19c30f1f731d70ee24434db003b674b9010"
JOBS = (
    ("audit/cde_audit.py",),
    ("aligned/checks/gold/check.py",),
    ("aligned/checks/packed/candidate31.py", "--profile", "fast"),
    ("aligned/checks/packed/head_options.py", "--fast512"),
    ("aligned/checks/packed/controls.py",),
    ("aligned/checks/tensor/numeric.py",),
    ("audit/g_audit.py",),
    ("aligned/checks/indexed/indexed.py",),
    ("audit/f_audit.py",),
    ("audit/b_audit.py",),
)


def verify(paper):
    manifest = (BASE / "SHA256SUMS").read_text(encoding="ascii")
    if hashlib.sha256(manifest.encode()).hexdigest() != MANIFEST:
        raise ValueError("Unexpected SHA256SUMS")
    expected = {}
    for record in manifest.splitlines():
        digest, name = record.split("  ", 1)
        data = (BASE / name).read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError("Local input mismatch in " + name)
        expected[name] = data
    if paper:
        with zipfile.ZipFile(paper) as z:
            for name, data in expected.items():
                if z.namelist().count(name) != 1 or z.read(name) != data:
                    raise ValueError("Archive mismatch in " + name)
    return len(expected)


def rows(output):
    expected = {("p79", 18446744069414584321), ("Indexed", 18446744069414584321)}
    expected.update((name, p) for p in (2013265921, 2130706433)
                    for name in ("Fast", "Block", "Swift", "Dense16", "Pure", "Parity", "Exact"))
    actual = [(s[0], int(s[1])) for s in map(str.split, output.splitlines())
              if len(s) == 8 and s[1].isdigit()]
    if len(actual) != 16 or set(actual) != expected:
        raise ValueError("Incomplete profile and field coverage")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paper", type=Path,
                        help="also compare all inputs to Column_Switch_Revised.zip")
    parser.add_argument("--log", type=Path, help="save transcripts as UTF-8 with LF line endings")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run without -O.")
    n = verify(args.paper)
    if n != 21:
        raise ValueError("Missing archived inputs")
    log = []

    def record(text):
        print(text, flush=True)
        log.append(text)

    record("CST2 finite checks | Python " + sys.version.split()[0] + " | assertions enabled")
    record(f"PASS {n} input files match SHA256SUMS")
    if args.paper:
        record(f"PASS {n} input files byte-identical to archive members")
    for name, *arguments in JOBS:
        record("\n$ python -B " + " ".join([name, *arguments]))
        script = BASE / name
        process = subprocess.run(
            [sys.executable, "-E", "-s", "-S", "-B", "-X", "utf8", script.name, *arguments],
            cwd=script.parent, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            encoding="utf-8", check=False)
        record(process.stdout.rstrip())
        if process.returncode:
            raise SystemExit(f"{name} exited with {process.returncode}")
        if name == "audit/b_audit.py":
            rows(process.stdout)
    record(f"\nPASS {len(JOBS)} commands, 9 profiles, 16 profile/field combinations")
    record("Finite arithmetic only. Probabilistic premises and implementation semantics are outside this replay.")
    if args.log:
        args.log.write_text("\n".join(log) + "\n", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
