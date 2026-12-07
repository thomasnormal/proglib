#!/usr/bin/env python3
import os
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCALAR = Path('/var/tmp/thomas-ahle/fleet2/artifacts/loader-walls-20261207/structured_type/scalar_mac.cpp')

def main():
    clang = os.environ.get('LEAN_C_CLANGXX', 'clang++')
    with tempfile.TemporaryDirectory(prefix='cpp20-front-door-design-', dir=os.environ.get('TMPDIR')) as d:
        for edition in ('c++20', 'c++23'):
            result = subprocess.run(
                [clang, '--no-default-config', '-std=' + edition, '-O0', '-c', str(SCALAR),
                 '-o', str(Path(d) / (edition + '.o'))],
                cwd=ROOT, capture_output=True, text=True, check=False)
            if result.returncode:
                raise SystemExit(edition + ' native compile failed\n' + result.stderr)
    rejected = subprocess.run(
        [str(ROOT / 'tools/leanc'), '--lang', 'c++', '--std', 'c++20', str(SCALAR)],
        cwd=ROOT, capture_output=True, text=True, check=False)
    if rejected.returncode == 0 or 'invalid choice' not in rejected.stderr:
        raise SystemExit('the front door must reject an unregistered c++20 profile')
    print('C++20 design: native C++20/C++23 compile agree; c++20 profile remains refused')

if __name__ == '__main__':
    main()
