#!/usr/bin/env python3
"""Differential receipt for an indexed unpacked aggregate member path."""
from pathlib import Path
import subprocess, tempfile
import os
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "typed_named_value_e.sv"
ENVELOPE = SOURCE.with_name(SOURCE.name + ".json")
TB = '''module tb;
  logic i; logic [3:0] result;
  typed_named_value_repro dut(.i(i), .result(result));
  initial begin
    i = 0; #1 $display("ROW i=0 result=%b", result);
    i = 1; #1 $display("ROW i=1 result=%b", result);
    i = 1'bx; #1 $display("ROW i=x result=%b", result);
    $finish;
  end
endmodule
'''
def run(cmd, cwd=ROOT, timeout=180):
    return subprocess.run(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, timeout=timeout)

def main():
    with tempfile.NamedTemporaryFile(suffix='.json') as out:
        p = subprocess.run(['python3','extractors/sv/extract.py','--top','typed_named_value_repro','-o',out.name,str(SOURCE)], cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if p.returncode or Path(out.name).read_bytes() != ENVELOPE.read_bytes():
            raise SystemExit('extractor envelope mismatch:\n' + p.stdout)
    print('extractor: envelope regenerates byte-identically')
    with tempfile.TemporaryDirectory(prefix='sv-typed-named-', dir='/dev/shm') as td:
        work = Path(td)
        tb = work / 'tb.sv'
        tb.write_text(TB)
        iverilog = run(['iverilog','-g2012','-s','tb','-o',str(work/'sim.vvp'),str(SOURCE),str(tb)], cwd=work)
        if iverilog.returncode == 0 or 'Unpacked structs not supported' not in iverilog.stdout:
            raise SystemExit('Icarus refusal changed:\n' + iverilog.stdout)
        print('Icarus Verilog 13.0: refuses unpacked structs, no value claim')
        version_result = run(['xrun', '-version'], cwd=work, timeout=30)
        version = next((line for line in version_result.stdout.splitlines()
                        if 'xrun(64)' in line), 'xrun version unavailable')
        if version == 'xrun version unavailable':
            raise SystemExit('Xcelium version unavailable:\n' + version_result.stdout)
        xrun = run(['xrun','-sv','-q','-timescale','1ns/1ps','-top','tb',str(SOURCE),str(tb)], cwd=work, timeout=60)
        rows = [line for line in xrun.stdout.splitlines() if line.startswith('ROW ')]
        if xrun.returncode != 0 or rows != ['ROW i=0 result=xxxx', 'ROW i=1 result=xxxx', 'ROW i=x result=xxxx']:
            raise SystemExit('Xcelium rows mismatch:\n' + xrun.stdout)
        print(f'Xcelium {version}: 3 rows MATCH')
if __name__ == '__main__':
    main()
