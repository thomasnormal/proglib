#!/usr/bin/env python3
"""F5 generate-if constant-function differential receipt."""
from pathlib import Path
import subprocess
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]

def main():
    subprocess.run(["lake", "env", "lean", str(HERE / "agree.lean")], cwd=ROOT, check=True, timeout=180)
    for backend in ("ecanon", "run2"):
        subprocess.run(["python3", "harness/sv/diff_test2.py", "--case", "generate_if_const_fn_f5", "--backend", backend, "--sim", "both", "--no-xcheck"], cwd=ROOT, check=True, timeout=180)
    mem = subprocess.run(["lake", "env", "lean", "--run", "harness/sv/runner_mem2.lean", str(HERE / "gen_if_const_fn_demo.sv.json"), "harness/sv/cases2.json", "generate_if_const_fn_f5", "src"], cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
    if mem.returncode == 0 or "memory RHS 'pipe_q' is not declared" not in mem.stdout:
        raise RuntimeError(f"memory route result was not the expected named refusal:\n{mem.stdout}")
    print("memory route: expected packed-vector refusal at memory RHS")
if __name__ == "__main__":
    main()
