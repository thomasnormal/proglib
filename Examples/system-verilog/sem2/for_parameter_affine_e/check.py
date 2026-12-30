#!/usr/bin/env python3
from pathlib import Path
import shutil, subprocess, tempfile
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SRC = HERE / 'for_parameter_affine_e.sv'
def run(cmd, cwd=ROOT):
    p = subprocess.run(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=180)
    if p.returncode:
        raise RuntimeError(p.stdout)
    return p.stdout
def main():
    run(['python3', 'extractors/sv/extract.py', '--top', 'for_parameter_affine_e',
         '-o', str(HERE / (SRC.name + '.json')), str(SRC.relative_to(ROOT))])
    run(['lake', 'env', 'lean', str(HERE / 'agree.lean')])
    for sim in ['iverilog'] + (['xrun'] if shutil.which('xrun') else []):
        with tempfile.TemporaryDirectory(prefix='sv-for-affine-') as d:
            tb = Path(d) / 'tb.sv'
            tb.write_text('''module tb; logic [7:0] a; wire y;
              for_parameter_affine_e #(.N(4)) dut(a,y);
              initial begin
                a=8'h00; #1 $display("ROW 00 %b", y);
                a=8'h01; #1 $display("ROW 01 %b", y);
                a=8'h04; #1 $display("ROW 04 %b", y);
                a=8'ha5; #1 $display("ROW a5 %b", y);
                a=8'hx5; #1 $display("ROW x5 %b", y);
                a=8'hz5; #1 $display("ROW z5 %b", y); $finish;
              end endmodule''')
            if sim == 'iverilog':
                exe = str(Path(d) / 'sim')
                run(['iverilog', '-g2012', '-s', 'tb', '-o', exe,
                     str(SRC), str(tb)], d)
                out = run(['vvp', exe], d)
                ver = run(['iverilog', '-V'], d).splitlines()[0]
            else:
                out = run(['xrun', '-sv', '-q', '-timescale', '1ns/1ps',
                           '-top', 'tb', str(SRC), str(tb)], d)
                ver = run(['xrun', '-version'], d).splitlines()[0]
            rows = [line for line in out.splitlines() if line.startswith('ROW ')]
            if len(rows) != 6:
                raise RuntimeError(f'{sim}: expected six rows, got {rows}')
            print(f'{ver}: six source rows observed')
    print('canonical E: affine parameter-bound procedural loop admitted at N=4')
if __name__ == '__main__':
    main()
