#!/usr/bin/env python3
"""Source-derived C++23 overloaded-operator wall rows."""
from __future__ import print_function
import os, subprocess, tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
EXTRACT=ROOT/'extractors/c/extract.py'; RUNNER=ROOT/'.lake/build/bin/c-torture-run'
CASES=[
 ('operator-plus','struct R { int x; R operator+(const R& o) const { return {x+o.x}; } }; int main(){R a{1},b{2}; return (a+b).x==3?0:1;}'),
 ('operator-call','struct F { int operator()(int x) const { return x+1; } }; int main(){return F{}(2)==3?0:1;}'),
 ('operator-subscript','struct R { int a[2]; int& operator[](int i){return a[i];} }; int main(){R r{{3,4}}; return r[1]==4?0:1;}'),
]
def run(c,t=180): return subprocess.run(c,cwd=str(ROOT),capture_output=True,text=True,timeout=t)
def main():
 clang=os.environ.get('LEAN_C_CLANGXX','clang++')
 if not RUNNER.exists(): raise SystemExit('build c-torture-run first')
 with tempfile.TemporaryDirectory(prefix='cpp-operator-wall-') as d:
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
   m=run([str(RUNNER),'--single',str(e),'4096'])
   if 'unsupported\t' not in m.stdout+m.stderr: raise SystemExit(name+': silently admitted\n'+m.stdout+m.stderr)
 print('C++ overloaded-operator wall: 3/3 loud REFUSE; native O0/O2/ASan+UBSan agree')
if __name__=='__main__': raise SystemExit(main())
