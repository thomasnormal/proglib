#!/usr/bin/env python3
from pathlib import Path
import json, os, signal, shutil, subprocess, tempfile, sys
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / 'harness/sv'))
from xcelium_probe import probe_xcelium

def run(cmd, cwd=ROOT):
    p = subprocess.Popen(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE, start_new_session=True)
    try:
        out, err = p.communicate(timeout=180)
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        out, err = p.communicate()
        raise RuntimeError('timeout')
    if p.returncode:
        raise RuntimeError(out + err)
    return out

def rows(output):
    return [line.split()[1:] for line in output.splitlines() if line.startswith('ROW ')]

def main():
    envelope = HERE / 'generate_hierarchy_memory_canonical_e.sv.json'
    refusal = "genvar 'g' of generate block 'gen' is unbound"
    census = run(['python3', 'harness/sv/refusal_census.py', 'ordinary', str(envelope)])
    if not any(json.loads(line).get('message') == refusal for line in census.splitlines()):
        raise RuntimeError('missing exact ordinary refusal:\n' + census)
    run(['lake', 'env', 'lean', str(HERE / 'agree.lean')])
    oracle = run(['lake', 'env', 'lean', '--run', str(HERE / 'oracle.lean')])
    if f'E REFUSAL {refusal}' not in oracle:
        raise RuntimeError('unexpected E result: ' + oracle)
    print('E: REFUSED ' + refusal)
    expected = [['i=0', 'q=xxxx']]
    src = str(HERE / 'generate_hierarchy_memory_canonical_e.sv')
    tb = str(HERE / 'generate_hierarchy_memory_canonical_e_tb.sv')
    with tempfile.TemporaryDirectory(prefix='sv-e-generated-hierarchy-') as work:
        exe = str(Path(work) / 'sim')
        run(['iverilog', '-g2012', '-s', 'generate_hierarchy_memory_canonical_e_tb',
             '-o', exe, src, tb], work)
        actual = rows(run(['vvp', exe], work))
    if actual != expected:
        raise RuntimeError(f'Icarus: {actual} != {expected}')
    print('Icarus Verilog 13.0: 1 row MATCH')
    if shutil.which('xrun'):
        status, details = probe_xcelium()
        print(details)
        if status == 0:
            with tempfile.TemporaryDirectory(prefix='sv-e-generated-hierarchy-') as work:
                actual = rows(run(['xrun', '-sv', '-q', '-top',
                                   'generate_hierarchy_memory_canonical_e_tb', src, tb], work))
            if actual != expected:
                raise RuntimeError(f'Xcelium: {actual} != {expected}')
            print('Xcelium 24.03-s004: 1 row MATCH')

if __name__ == '__main__':
    main()
