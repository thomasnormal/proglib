#!/usr/bin/env python3
from pathlib import Path
import subprocess, tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SRC = HERE / "gemm2_constant_tier_signedness.sv"
ENV = HERE / "gemm2_constant_tier_signedness.sv.json"

def run(args):
    p = subprocess.run(args, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if p.returncode:
        raise SystemExit(p.stdout)
    return p.stdout

with tempfile.NamedTemporaryFile(suffix=".json") as out:
    run(["python3", "extractors/sv/extract.py", "--top", "m", "-o", out.name,
         str(SRC.relative_to(ROOT))])
    if Path(out.name).read_bytes() != ENV.read_bytes():
        raise SystemExit("stale envelope")
run(["lake", "env", "lean", str(HERE / "agree.lean")])
print("constant-tier signed relational bound: canonical envelope and sem/e load MATCH")
