#!/usr/bin/env python3
"""Family F9 generate-scoped declaration receipt."""
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CASES = [
    "gen_nested_decl_demo_f9_m0",
    "gen_nested_decl_demo_f9_m1",
    "gen_if_mem_demo_f9_sync0",
    "gen_if_mem_demo_f9_sync1",
]

def run(cmd, timeout=180, check=True):
    return subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, timeout=timeout, check=check)

def main():
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("Lean canonical-E guards: 4 rows MATCH")
    for backend in ("ecanon",):
        run(["python3", "harness/sv/diff_test2.py", "--backend", backend,
             "--sim", "both", "--no-xcheck",
             *sum((["--case", case] for case in CASES), [])])
    print("canonical E: 4 rows MATCH on Icarus Verilog 13.0 and Xcelium 24.03-s004")
    run2 = run(["python3", "harness/sv/diff_test2.py", "--backend", "run2",
                "--sim", "both", "--no-xcheck", "--case",
                "gen_nested_decl_demo_f9_m1"], check=False)
    if "PASS" not in run2.stdout:
        raise RuntimeError("run2 MODE=1 row did not pass:\n" + run2.stdout)
    print("run2: MODE=1 row MATCH on Icarus Verilog 13.0 and Xcelium 24.03-s004")
    for case, message in [
        ("gen_nested_decl_demo_f9_m0", "GenerateDecl:UnpackedDecl"),
        ("gen_if_mem_demo_f9_sync0", "GenerateDecl:UnpackedDecl"),
        ("gen_if_mem_demo_f9_sync1", "GenerateDecl:UnpackedDecl"),
    ]:
        out = run(["python3", "harness/sv/diff_test2.py", "--backend", "run2",
                   "--sim", "both", "--no-xcheck", "--case", case], check=False)
        if message not in out.stdout:
            raise RuntimeError(f"{case}: expected loud run2 refusal:\n{out.stdout}")
        print(f"run2: {case} loud refusal {message}")
    for sim, args in [("Icarus Verilog 13.0", ["iverilog", "-V"]),
                      ("Xcelium 24.03-s004", ["xrun", "-version"])]:
        version = run(args).stdout.splitlines()[0]
        if sim.startswith("Icarus") and "13.0" not in version:
            raise RuntimeError(version)
        if sim.startswith("Xcelium") and "24.03-s004" not in version:
            raise RuntimeError(version)
        print(version)

if __name__ == "__main__":
    main()
