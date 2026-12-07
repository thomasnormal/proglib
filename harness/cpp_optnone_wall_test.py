#!/usr/bin/env python3
from __future__ import print_function
import os, subprocess, tempfile
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / 'tools/leanc'
CASES = [
    ('optnone', '__attribute__((optnone)) int kept(){ int x=1; return x+1; } int main(){ return kept()-2; }'),
    ('no_stack_protector', '__attribute__((no_stack_protector)) int kept(){ return 2; } int main(){ return kept()-2; }'),
]

def run(command, timeout=120):
    return subprocess.run(command, cwd=str(ROOT), capture_output=True, text=True,
                          timeout=timeout, check=False)

def main():
    clang = os.environ.get('LEAN_C_CLANGXX', 'clang++')
    with tempfile.TemporaryDirectory(prefix='cpp-optnone-wall-',
                                     dir=os.environ.get('TMPDIR')) as directory:
        work = Path(directory)
        for index, (name, source) in enumerate(CASES):
            path = work / f'{index}.cpp'
            path.write_text(source)
            for optimization, suffix in [('-O0', 'o0'), ('-O2', 'o2'), ('-O0', 'san')]:
                binary = work / f'{index}.{suffix}'
                flags = [clang, '--no-default-config', '-std=c++23', optimization,
                         '-fno-strict-aliasing']
                if suffix == 'san':
                    flags += ['-fsanitize=undefined,address', '-fno-sanitize-recover=all']
                compile_result = run(flags + [str(path), '-o', str(binary)])
                if compile_result.returncode:
                    raise SystemExit(name + ': native compile failed\n' + compile_result.stderr)
                execution = run([str(binary)], 30)
                if execution.returncode:
                    raise SystemExit(name + ': native result disagrees')
            frontdoor = run([str(LEANC), '--lang', 'c++', str(path), '--cache',
                             str(work / 'cache'), '--fuel', '4096', '--compare', '--json'])
            if frontdoor.returncode not in (0, 2):
                raise SystemExit(name + ': unexpected front-door failure\n' + frontdoor.stderr)
            print(name + ': front-door result' if frontdoor.stdout.strip() else name + ': REFUSE')
    print('C++ optnone/no_stack_protector wall: native O0/O2/ASan+UBSan agree')

if __name__ == '__main__':
    main()
