#!/usr/bin/env python3
"""Source-derived C++23 lambda and closure wall rows."""
from __future__ import print_function
import os, subprocess, tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
EXTRACT=ROOT/'extractors/c/extract.py'; RUNNER=ROOT/'.lake/build/bin/c-torture-run'
CASES=[
 ('lambda-call','int main(){ auto f=[](int x){return x+1;}; return f(2)==3?0:1; }'),
 ('lambda-capture-value','int main(){ int x=3; auto f=[x](){return x;}; return f()==3?0:1; }'),
 ('lambda-capture-ref','int main(){ int x=3; auto f=[&x](){x=4;}; f(); return x==4?0:1; }'),
]
def run(c,t=180): return subprocess.run(c,cwd=str(ROOT),capture_output=True,text=True,timeout=t)
def main():
 clang=os.environ.get('LEAN_C_CLANGXX','clang++')
 if not RUNNER.exists(): raise SystemExit('build c-torture-run first')
 with tempfile.TemporaryDirectory(prefix='cpp-lambda-wall-') as d:
  w=Path(d)
  extracts=0; refuses=0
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
   if x.returncode:
    extracts += 1
    continue
   m=run([str(RUNNER),'--single',str(e),'4096']); print(name,m.returncode,m.stdout.strip(),m.stderr.strip()); refuses += 1
 print('C++ lambda wall: %d loud REFUSE, %d EXTRACT; native O0/O2/ASan+UBSan agree' % (refuses, extracts))
if __name__=='__main__': raise SystemExit(main())
