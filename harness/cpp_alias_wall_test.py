#!/usr/bin/env python3
import os, subprocess, tempfile
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / 'tools' / 'leanc'
CASES = [
 ('function', 'extern "C" int target(){return 5;} extern "C" int alias_fn() __attribute__((alias("target"))); int main(){return alias_fn()-5;}'),
 ('const', 'extern "C" int target(){return 6;} extern "C" int alias_fn() __attribute__((alias("target"))); int main(){return alias_fn()-6;}'),
]
def run(cmd, timeout=120): return subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, timeout=timeout, check=False)
def main():
 clang=os.environ.get('LEAN_C_CLANGXX','clang++')
 with tempfile.TemporaryDirectory(prefix='cpp-alias-wall-', dir=os.environ.get('TMPDIR')) as d:
  w=Path(d)
  for i,(name,src) in enumerate(CASES):
   p=w/f'{i}.cpp'; p.write_text(src)
   for opt,suf in [('-O0','o0'),('-O2','o2'),('-O0','san')]:
    b=w/f'{i}.{suf}'; flags=[clang,'--no-default-config','-std=c++23',opt,'-fno-strict-aliasing']
    if suf=='san': flags += ['-fsanitize=undefined,address','-fno-sanitize-recover=all']
    c=run(flags+[str(p),'-o',str(b)])
    if c.returncode: raise SystemExit(name+': native compile failed\n'+c.stderr)
    r=run([str(b)],30)
    if r.returncode: raise SystemExit(name+': native result disagrees: '+str(r.returncode))
   r=run([str(LEANC),'--lang','c++',str(p),'--cache',str(w/'cache'),'--fuel','4096','--compare','--json'])
   output = r.stdout + r.stderr
   if r.returncode != 3 or r'unsupported\tC++ linkage declaration is not converted' not in output:
    raise SystemExit(name+': expected loud linkage refusal\n'+output)
   print(name+': REFUSE')
 print('C++ alias wall: 2 loud REFUSE; native O0/O2/ASan+UBSan agree')
if __name__=='__main__': main()
