#!/usr/bin/env python3
from pathlib import Path
import subprocess
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
def run(cmd):
    r = subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=180)
    if r.returncode: raise RuntimeError(f"{cmd} exited {r.returncode}\n{r.stdout}")
    return r.stdout
def main():
    generated = HERE / "generated.json"
    run(["python3", "extractors/sv/extract.py", "--top", "function_local_array_runtime_e",
         "-o", str(generated), str(HERE / "function_local_array_runtime_e.sv")])
    if generated.read_bytes() != (HERE / "function_local_array_runtime_e.sv.json").read_bytes():
        raise RuntimeError("stale envelope")
    generated.unlink()
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("ordinary route: automatic function local unpacked array admitted")
    print("parser nodes retained: local declaration, indexed writes, indexed read")
if __name__ == "__main__": main()
