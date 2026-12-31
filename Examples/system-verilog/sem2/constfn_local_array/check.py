#!/usr/bin/env python3
from pathlib import Path
import subprocess
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
def main():
    generated = HERE / "generated.json"
    subprocess.run(["python3", "extractors/sv/extract.py", "--top", "constfn_local_array", "-o", str(generated), str(HERE / "constfn_local_array.sv")], cwd=ROOT, check=True, timeout=180)
    if generated.read_bytes() != (HERE / "constfn_local_array.sv.json").read_bytes():
        raise RuntimeError("stale envelope")
    generated.unlink()
    subprocess.run(["lake", "env", "lean", str(HERE / "agree.lean")], cwd=ROOT, check=True, timeout=180)
    print("canonical E: P_OK=1 through constant-function local-array evaluation")
if __name__ == "__main__": main()
