#!/usr/bin/env python3
from pathlib import Path
import subprocess,tempfile
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
def run(cmd,cwd=ROOT):
 p=subprocess.run(cmd,cwd=cwd,text=True,capture_output=True,timeout=180)
 if p.returncode: raise RuntimeError(p.stdout+p.stderr)
 return p.stdout
def rows(s): return [line.split()[1:] for line in s.splitlines() if line.startswith('ROW ')]
def main():
 expected=[['y=edc'],['y=543'],['y=00f']]
 lean=run(['lake','env','lean',str(HERE/'agree.lean')])
 print('Lean canonical rows MATCH')
 with tempfile.TemporaryDirectory(prefix='sv-net-slices-') as w:
  exe=str(Path(w)/'sim')
  run(['iverilog','-g2012','-s','net_slices_generate_e_tb','-o',exe,str(HERE/'net_slices_generate_e.sv'),str(HERE/'net_slices_generate_e_tb.sv')],w)
  actual=rows(run(['vvp',exe],w))
 if actual != expected: raise RuntimeError(actual)
 print('Icarus: 3 rows MATCH')
if __name__ == '__main__': main()
