#!/usr/bin/env python3
"""Differential receipt for the hierarchical parent-memory wall."""
from pathlib import Path
import shutil, subprocess, tempfile
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "w15_hier_mem_e.sv"
ENVELOPE = HERE / "w15_hier_mem_e.sv.json"
EXPECTED = [
    ["1", "0", "11", "11", "1"],
    ["1", "2", "a5", "a5", "1"],
    ["0", "0", "ff", "11", "0"],
    ["0", "2", "00", "a5", "0"],
]
def run(cmd, cwd=ROOT):
    p = subprocess.run(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=180)
    if p.returncode:
        raise RuntimeError(f"{cmd} exited {p.returncode}:\n{p.stdout}")
    return p.stdout
def rows(out):
    return [line.split() for line in out.splitlines()
            if line and line[0] in "01" and len(line.split()) == 5]
def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "m_parent_mem",
             "-o", generated.name, str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("E: hierarchical parent memory admitted through canonical hierarchy route")
    for sim in ("iverilog", "xrun"):
        if sim == "xrun" and not shutil.which("xrun"):
            print("Xcelium 24.03-s004: unavailable; no result")
            continue
        with tempfile.TemporaryDirectory(prefix="sv-w15-hier-") as work:
            work = Path(work)
            if sim == "iverilog":
                exe = work / "sim"
                run(["iverilog", "-g2012", "-s", "tb_w15", "-o", str(exe),
                     str(SOURCE), str(HERE / "w15_hier_mem_e_tb.sv")], work)
                out = run(["vvp", str(exe)], work)
                version = run(["iverilog", "-V"], work).splitlines()[0]
            else:
                inp = work / "xrun.input"
                inp.write_text("run\nexit\n")
                out = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                           "-top", "tb_w15", "-input", str(inp), str(SOURCE),
                           str(HERE / "w15_hier_mem_e_tb.sv")], work)
                version = run(["xrun", "-version"], work).splitlines()[0]
            got = rows(out)
            if got != EXPECTED:
                raise RuntimeError(f"{sim}: {got} != {EXPECTED}")
            if "PASS w15" not in out:
                raise RuntimeError(f"{sim}: missing PASS marker")
            print(f"{version}: 4 rows MATCH")
if __name__ == "__main__":
    main()
