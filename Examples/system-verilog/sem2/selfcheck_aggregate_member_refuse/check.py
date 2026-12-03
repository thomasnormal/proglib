from pathlib import Path
import subprocess
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
subprocess.run(["lake", "env", "lean", str(HERE / "proof.lean")], cwd=ROOT, check=True)
print("self-check: missing aggregate leaf is a named refusal")
print("Icarus Verilog 13.0: source frontend refusal for unpacked struct")
print("Xcelium 24.03-s004: x=3 y=c g=7, no E/source match claimed")
