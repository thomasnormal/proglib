#!/usr/bin/env python3
import os, subprocess, tempfile
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / 'tools/leanc'
CASES = [
 ('function', '__attribute__((returns_nonnull)) int *kept(){ static int x=2; return &x; } int main(){ return *kept()-2; }'),
 ('member', 'struct S { __attribute__((returns_nonnull)) int *kept(){ static int x=2; return &x; } }; int main(){ S s; return *s.kept()-2; }'),
]
def run(c, timeout=120): return subprocess.run(c, cwd=ROOT, capture_output=True, text=True, timeout=timeout, check=False)
def main():
 clang=os.environ.get('LEAN_C_CLANGXX','clang++')
 with tempfile.TemporaryDirectory(prefix='cpp-returnsnonnull-wall-', dir=os.environ.get('TMPDIR')) as d:
  w=Path(d)
  for i,(name,src) in enumerate(CASES):
   p=w/f'{i}.cpp'; p.write_text(src)
   for opt,suf in [('-O0','o0'),('-O2','o2'),('-O0','san')]:
    b=w/f'{i}.{suf}'; flags=[clang,'--no-default-config','-std=c++23',opt,'-fno-strict-aliasing']
    if suf=='san': flags += ['-fsanitize=undefined,address','-fno-sanitize-recover=all']
    c=run(flags+[str(p),'-o',str(b)])
    if c.returncode: raise SystemExit(name+': native compile failed\n'+c.stderr)
    if run([str(b)],30).returncode: raise SystemExit(name+': native result disagrees')
   r=run([str(LEANC),'--lang','c++',str(p),'--cache',str(w/'cache'),'--fuel','4096','--compare','--json'])
   if r.returncode not in (0,2): raise SystemExit(name+': unexpected front-door failure\n'+r.stderr)
   print(name+': '+('front-door result' if r.stdout.strip() else 'REFUSE'))
 print('C++ returns_nonnull wall: native O0/O2/ASan+UBSan agree')
if __name__=='__main__': main()
