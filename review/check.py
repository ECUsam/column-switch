"""Recompute all eight rows from the printed parameters. Use Python 3.12."""
import subprocess
import sys
from pathlib import Path
from hashlib import sha256
import re

here=Path(__file__).resolve().parent
if not __debug__:raise SystemExit("Enable assertions.")
r=subprocess.run([sys.executable,"-B","-X","utf8","independent.py"],cwd=here,
                 check=True,capture_output=True,encoding="utf8")
assert r.stdout==(here/'bounds.csv').read_text(encoding='utf8')
proof=(here/'WorkLedger.lean').read_text(encoding='utf8')
audit=(here/'work-audit.txt').read_text(encoding='utf8')
assert sha256(proof.encode()).hexdigest() in audit
assert audit.rstrip().endswith("Exit 0") and "sorryAx" not in audit
assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',proof)
assert set(re.findall(r'^theorem (\w+)',proof,re.M))==set(re.findall(
    r"^'RationalSwitch\.WorkLedger\.(\w+)' depends on axioms: \[propext, Classical.choice, Quot.sound\]$",audit,re.M))
print('PASS eight independently recomputed profiles and saved ledger audit. Run check_ledger.py for a fresh Lean build.')
