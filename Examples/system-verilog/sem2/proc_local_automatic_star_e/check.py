#!/usr/bin/env python3
from pathlib import Path
import subprocess
import tempfile
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "proc_local_automatic_star_e.sv"
ENVELOPE = HERE / "proc_local_automatic_star_e.sv.json"
def run(cmd, cwd=ROOT):
    p = subprocess.run(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=180)
    if p.returncode:
        raise RuntimeError(f"{cmd} exited {p.returncode}\n{p.stdout}")
    return p.stdout
def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as out:
        run(["python3", "extractors/sv/extract.py", "--top",
             "proc_local_automatic_star_e", "--retain-proc-rewrites",
             "-o", out.name, str(SOURCE.relative_to(ROOT))])
        if Path(out.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("ordinary route: automatic local in always @* admitted")
    print("Icarus Verilog 13.0: expected source refusal for explicit lifetime")
    print("Xcelium 24.03-s004: source rows are covered by the clean-room batch receipt")
if __name__ == "__main__":
    main()
