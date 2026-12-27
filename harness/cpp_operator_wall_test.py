#!/usr/bin/env python3
"""Source-derived C++23 overloaded-operator wall rows."""
from __future__ import print_function
import os, subprocess, tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
EXTRACT=ROOT/'extractors/c/extract.py'; RUNNER=ROOT/'.lake/build/bin/c-torture-run'
CASES=[
 ('operator-plus-scalar', 'struct R { int x; int operator+(int y) const { return x+y; } }; int main(){R r{4}; return r+3==7?0:1;}', True),
 ('operator-plus-free-record-parameter', 'struct R { int x; }; int operator+(R a, int y){ return a.x+y; } int main(){R r{4}; return r+3==7?0:1;}', False),
 ('operator-plus-aggregate', 'struct R { int x; R operator+(const R& o) const { return {x+o.x}; } }; int main(){R a{1},b{2}; return (a+b).x==3?0:1;}', False),
 ('operator-call', 'struct F { int operator()(int x) const { return x+1; } }; int main(){return F{}(2)==3?0:1;}', False),
 ('operator-plus-assign', 'struct R { int x; R& operator+=(int y){ x += y; return *this; } }; int main(){R r{4}; r += 3; return r.x==7?0:1;}', False),
 ('operator-shift', 'struct R { int x; R operator<<(int y) const { return {x+y}; } }; int main(){R r{4}; return (r<<3).x==7?0:1;}', False),
 ('operator-subscript', 'struct R { int a[2]; int& operator[](int i){return a[i];} }; int main(){R r{{3,4}}; return r[1]==4?0:1;}', False),
]
def run(c,t=180): return subprocess.run(c,cwd=str(ROOT),capture_output=True,text=True,timeout=t)
def main():
 clang=os.environ.get('LEAN_C_CLANGXX','clang++')
 if not RUNNER.exists(): raise SystemExit('build c-torture-run first')
 with tempfile.TemporaryDirectory(prefix='cpp-operator-wall-') as d:
  w=Path(d)
  for i,(name,src,admitted) in enumerate(CASES):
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
   output=m.stdout+m.stderr
   if admitted:
    if m.returncode != 0 or 'ok\t0' not in output: raise SystemExit(name+': expected admitted model result\n'+output)
   elif 'unsupported\t' not in output: raise SystemExit(name+': silently admitted\n'+output)
 print('C++ overloaded-operator wall: member scalar operator+(int) admitted; free record-parameter operator+, aggregate/operator()/assignment/shift/subscript remain loud REFUSE; native O0/O2/ASan+UBSan agree')
if __name__=='__main__': raise SystemExit(main())
