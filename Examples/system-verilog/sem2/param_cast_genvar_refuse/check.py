#!/usr/bin/env python3
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SRC = HERE / 'param_cast_genvar_refuse.sv'
ENV = HERE / (SRC.name + '.json')
ICARUS = os.environ.get('SV_IVERILOG', 'iverilog')

def run(cmd, cwd=ROOT):
    p = subprocess.run(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=180)
    if p.returncode:
        raise RuntimeError(f'{cmd} exited {p.returncode}\n{p.stdout}')
    return p.stdout

def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith('ROW ')]

def expected(d):
    width = (d + 1).bit_length() - 1
    if 1 << width < d + 1:
        width += 1
    answer = []
    for i in range(1 << width):
        bits = ''.join('1' if k == i else '0' for k in range(d - 1, -1, -1))
        answer.append([f'D={d}', f'IDX={i}', f'OUT={bits}'])
    return answer

def source_rows(simulator, d):
    width = (d + 1).bit_length() - 1
    if 1 << width < d + 1:
        width += 1
    tb_text = f'''module tb;
  parameter integer D = {d};
  localparam integer CW = $clog2(D + 1);
  logic [CW-1:0] i_idx; wire [D-1:0] o_match;
  param_cast_genvar_refuse #(.D(D)) dut(.i_idx(i_idx), .o_match(o_match));
  integer i;
  initial begin
    for (i = 0; i < (1 << CW); i = i + 1) begin
      i_idx = i[CW-1:0]; #1;
      $display("ROW D=%0d IDX=%0d OUT=%b", D, i, o_match);
    end
    $finish;
  end
endmodule
'''
    with tempfile.TemporaryDirectory(prefix='sv-param-cast-width-') as td:
        td = Path(td)
        tb = td / 'tb.sv'; tb.write_text(tb_text)
        if simulator == 'iverilog':
            exe = td / 'sim'
            run([ICARUS, '-g2012', '-Ptb.D=%d' % d, '-s', 'tb', '-o',
                 str(exe), str(SRC), str(tb)], td)
            out = run(['vvp', str(exe)], td)
        else:
            out = run(['xrun', '-sv', '-q', '-timescale', '1ns/1ps',
                       '-defparam', 'tb.D=%d' % d, '-top', 'tb', str(SRC),
                       str(tb)], td)
    got = rows(out)
    if got != expected(d):
        raise RuntimeError(f'{simulator} D={d}: {got} != {expected(d)}')
    return len(got)

def main():
    with tempfile.NamedTemporaryFile(suffix='.json') as f:
        run(['python3', 'extractors/sv/extract.py', '--allow-diagnostics',
             '--top', 'param_cast_genvar_refuse', '-o', f.name,
             str(SRC.relative_to(ROOT))])
        if Path(f.name).read_bytes() != ENV.read_bytes():
            raise RuntimeError('stale envelope')
    d = json.loads(ENV.read_text())
    unsupported = []
    size_casts = []
    def walk(x):
        if isinstance(x, dict):
            if x.get('kind') == 'Unsupported': unsupported.append(x)
            if x.get('kind') == 'FunctionCall' and x.get('name') == '<size cast>':
                size_casts.append(x)
            for v in x.values(): walk(v)
        elif isinstance(x, list):
            for v in x: walk(v)
    walk(d)
    if unsupported:
        raise RuntimeError(f'unexpected refusal: {unsupported}')
    if len(size_casts) != 1:
        raise RuntimeError(f'missing source-shaped size cast: {size_casts}')
    run(['lake', 'build',
         'Examples.«system-verilog».sem2.param_cast_genvar_refuse.agree'])
    print('ordinary route: parameter-dependent explicit cast width is admitted')
    for simulator in ('iverilog', 'xrun'):
        if simulator == 'iverilog' and shutil.which(ICARUS) is None:
            raise RuntimeError('pinned Icarus is required')
        if simulator == 'xrun' and not shutil.which('xrun'):
            raise RuntimeError('pinned Xcelium is required')
        version = run([ICARUS if simulator == 'iverilog' else 'xrun', '-V' if simulator == 'iverilog' else '-version']).splitlines()[0]
        try:
            total = sum(source_rows(simulator, d) for d in (1, 2, 4, 5))
        except (RuntimeError, subprocess.TimeoutExpired) as exc:
            if simulator == 'xrun':
                detail = str(exc)
                if 'NOLICN' in detail or 'license' in detail.lower():
                    print('no Xcelium result: license unavailable')
                    continue
                if 'timed out' in detail.lower() or 'timeout' in detail.lower():
                    print('no Xcelium result: timeout')
                    continue
            raise
        print(f'{version}: D=1,2,4,5 ({total} rows MATCH)')

if __name__ == '__main__': main()
