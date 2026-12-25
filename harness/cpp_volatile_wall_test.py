#!/usr/bin/env python3
"""Source-derived C++23 volatile-access wall rows."""
from __future__ import print_function
import os, subprocess, tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
EXTRACT=ROOT/'extractors/c/extract.py'; RUNNER=ROOT/'.lake/build/bin/c-torture-run'
CASES=[
 ('volatile-read','int main(){ volatile int x=3; return x==3?0:1; }'),
 ('volatile-write','int main(){ volatile int x=3; x=7; return x==7?0:1; }'),
 ('volatile-array-write','int main(){ volatile int a[1]={0}; a[0]=4; return a[0]==4?0:1; }'),
 ('volatile-increment','int main(){ volatile int x=3; x++; return x==4?0:1; }'),
 ('volatile-pointer','int main(){ volatile int x=3; volatile int *p=&x; return *p==3?0:1; }'),
 ('volatile-reference-binding','int main(){ volatile int x=3; volatile int &r=x; return r==3?0:1; }'),
 ('static-reference','int main(){ static int x=2; int &r=x; r++; return x==3?0:1; }'),
 ('parameter-reference','int use(int value){ int &r=value; return r; } int main(){ return use(4)==4?0:1; }'),
]
def run(c,t=180): return subprocess.run(c,cwd=str(ROOT),capture_output=True,text=True,timeout=t)
def main():
 clang=os.environ.get('LEAN_C_CLANGXX','clang++')
 if not RUNNER.exists(): raise SystemExit('build c-torture-run first')
 with tempfile.TemporaryDirectory(prefix='cpp-volatile-wall-') as d:
  w=Path(d)
  for i,(name,src) in enumerate(CASES):
   p=w/f'{i}.cpp'; p.write_text(src); native=[]
   for opt,suf in [('-O0','o0'),('-O2','o2'),('-O0','san')]:
    b=w/f'{i}.{suf}'; flags=[clang,'--no-default-config','-std=c++23',opt,'-fno-strict-aliasing']
    if suf=='san': flags += ['-fsanitize=undefined,address','-fno-sanitize-recover=all']
    c=run(flags+[str(p),'-o',str(b)]); 
    if c.returncode: raise SystemExit(name+': compile failed\n'+c.stderr)
    native.append(run([str(b)],30))
   if any(x.returncode != 0 for x in native): raise SystemExit(name+': native disagreement')
   e=w/f'{i}.json'; x=run(['python3',str(EXTRACT),'--lang','c++','-o',str(e),str(p)])
   if x.returncode: raise SystemExit(name+': extraction failed\n'+x.stderr)
   m=run([str(RUNNER),'--single',str(e),'4096']); print(name,m.returncode,m.stdout.strip(),m.stderr.strip())
   if name in ('volatile-read','volatile-write','volatile-array-write','volatile-increment',
               'volatile-pointer','volatile-reference-binding','static-reference') and \
      'unsupported\t' not in m.stdout+m.stderr: raise SystemExit(name+': expected loud refusal')
   if name == 'parameter-reference' and 'ok\t0' not in m.stdout+m.stderr:
    raise SystemExit(name+': expected MATCH')
 print('C++ lvalue wall: 7 loud REFUSE, 1 parameter-reference MATCH; native O0/O2/ASan+UBSan agree')
if __name__=='__main__': raise SystemExit(main())
