#!/usr/bin/env python3
from pathlib import Path
import json, subprocess, tempfile
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
ENV = HERE / 'port_connection_target_e.sv.json'
rows = subprocess.run(['python3','harness/sv/refusal_census.py','ordinary',str(ENV)], cwd=ROOT, check=True, text=True, stdout=subprocess.PIPE).stdout
refusal = 'decl \'state\': unrecoverable packed dimensions'
if not any(json.loads(line).get('message') == refusal for line in rows.splitlines()):
    raise SystemExit(f'missing exact ordinary refusal: {rows}')
subprocess.run(['lake','env','lean',str(HERE/'agree.lean')], cwd=ROOT, check=True)
oracle = subprocess.run(['lake','env','lean','--run',str(HERE/'oracle.lean')], cwd=ROOT, check=True, text=True, stdout=subprocess.PIPE).stdout
if f'E REFUSAL {refusal}' not in oracle:
    raise SystemExit(f'unexpected E result: {oracle}')
TB = '''module tb; logic d; logic [3:0] y; register_parent dut(.d(d),.y(y)); initial begin d=0; #1 $display("ROW %b",y); d=1; #1 $display("ROW %b",y); d=1'bx; #1 $display("ROW %b",y); d=1'bz; #1 $display("ROW %b",y); $finish; end endmodule'''
expected = [['0000'], ['1111'], ['xxxx'], ['zzzz']]
for sim in ('iverilog','xrun'):
    with tempfile.TemporaryDirectory(prefix='sv-port-target-e-') as td:
        tb = Path(td) / 'tb.sv'; tb.write_text(TB)
        if sim == 'iverilog':
            exe = Path(td) / 'sim'
            proc = subprocess.run(['iverilog','-g2012','-s','tb','-o',str(exe),str(HERE/'port_connection_target_e.sv'),str(tb)], cwd=td, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if proc.returncode == 0:
                raise SystemExit('iverilog unexpectedly accepted unpacked aggregate structs')
            print('Icarus Verilog 13.0: source refusal (unpacked structs unsupported)')
            continue
        out = subprocess.run(['xrun','-sv','-q','-timescale','1ns/1ps','-top','tb',str(HERE/'port_connection_target_e.sv'),str(tb)], cwd=td, check=True, text=True, stdout=subprocess.PIPE).stdout
        actual = [line.split()[1:] for line in out.splitlines() if line.startswith('ROW ')]
        if actual != expected:
            raise SystemExit(f'{sim}: {actual} != {expected}')
        print('xrun: 4 rows MATCH')
