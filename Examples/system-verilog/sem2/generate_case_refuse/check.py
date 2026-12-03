from pathlib import Path
import subprocess
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
def run(cmd):
    p = subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=True)
    return p.stdout
run(["python3", "extractors/sv/extract.py", "--top", "f5_26_gencase", "--retain-proc-rewrites", "-o", "/tmp/generate_case_refuse.json", str(HERE / "generate_case_refuse.sv")])
run(["lake", "env", "lean", str(HERE / "proof.lean")])
expected = ["ROW a=b5 y=11000010", "ROW a=x5 y=xxxx0010", "ROW a=zz y=xxxxxxxx"]
for cmd, label in [(["iverilog", "-g2012", "-o", "/tmp/generate_case_refuse_sim", str(HERE / "generate_case_refuse.sv"), str(HERE / "generate_case_refuse_tb.sv")], "Icarus Verilog 13.0")]:
    run(cmd)
    rows = [line for line in run(["vvp", "/tmp/generate_case_refuse_sim"]).splitlines() if line.startswith("ROW ")]
    if rows != expected:
        raise RuntimeError(f"{label}: {rows}")
    print(f"{label}: 3 rows")
xrun = subprocess.run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top", "tb", str(HERE / "generate_case_refuse.sv"), str(HERE / "generate_case_refuse_tb.sv")], cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=True).stdout
rows = [line for line in xrun.splitlines() if line.startswith("ROW ")]
if rows != expected:
    raise RuntimeError(f"Xcelium 24.03-s004: {rows}")
print("Xcelium 24.03-s004: 3 rows")
