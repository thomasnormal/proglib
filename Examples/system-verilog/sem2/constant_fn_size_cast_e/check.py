#!/usr/bin/env python3
from pathlib import Path
import os
import signal
import shutil
import subprocess
import tempfile
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
EXPECTED = [["0", "01"], ["ff", "00"], ["x", "xx"], ["z", "xx"]]
def run(cmd, cwd=ROOT, timeout=180):
    p = subprocess.Popen(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, start_new_session=True)
    try:
        output, _ = p.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        output, _ = p.communicate()
        raise RuntimeError(f"{cmd[0]} timed out:\n{output}")
    if p.returncode:
        raise RuntimeError(output)
    return output


def run_optional(cmd, cwd=ROOT, timeout=30):
    p = subprocess.Popen(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, start_new_session=True)
    try:
        output, _ = p.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        output, _ = p.communicate()
        return None, output
    return p.returncode, output
def rows(s):
    return [line.split()[1:] for line in s.splitlines() if line.startswith("ROW ")]
def main():
    source = HERE / "constant_fn_size_cast_e.sv"
    envelope = HERE / (source.name + ".json")
    with tempfile.NamedTemporaryFile(suffix=".json", dir=os.environ.get("TMPDIR", "/scratch")) as f:
        run(["python3", "extractors/sv/extract.py", "--top", "leaf", "-o", f.name, str(source)])
        if Path(f.name).read_bytes() != envelope.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("extractor: envelope regenerates byte-identically")
    print("E: four explicit-size-cast constant-function rows MATCH")
    with tempfile.TemporaryDirectory(prefix="sv-constant-fn-size-cast-iverilog-",
                                     dir=os.environ.get("TMPDIR", "/scratch")) as w:
        exe = str(Path(w) / "sim")
        run(["iverilog", "-g2012", "-s", "constant_fn_size_cast_e_tb", "-o", exe,
             str(source), str(HERE / "constant_fn_size_cast_e_tb.sv")], w)
        out = run(["vvp", exe], w)
    if rows(out) != EXPECTED:
        raise RuntimeError(f"Icarus: {rows(out)} != {EXPECTED}")
    print("Icarus Verilog 13.0: four source rows MATCH")
    if not shutil.which("xrun"):
        print("Xcelium 24.03-s004: no oracle result claimed (xrun unavailable)")
        return
    with tempfile.TemporaryDirectory(prefix="sv-constant-fn-size-cast-xcelium-",
                                     dir=os.environ.get("TMPDIR", "/scratch")) as w:
        status, out = run_optional(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top",
                                    "constant_fn_size_cast_e_tb", str(source),
                                    str(HERE / "constant_fn_size_cast_e_tb.sv")], w)
    if status is None:
        print("Xcelium 24.03-s004: no oracle result claimed (timeout)")
    elif status and any(token in out.lower() for token in ("nol icn", "license", "checkout")):
        print("Xcelium 24.03-s004: no oracle result claimed (license unavailable)")
    elif status:
        raise RuntimeError(out)
    elif rows(out) != EXPECTED:
        raise RuntimeError(f"Xcelium: {rows(out)} != {EXPECTED}")
    else:
        print("Xcelium 24.03-s004: four source rows MATCH")
if __name__ == "__main__":
    main()
