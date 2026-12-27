#!/usr/bin/env python3
"""Source-derived C++23 namespace and linkage wall rows."""
from __future__ import print_function
import os, subprocess, tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
EXTRACT=ROOT/'extractors/c/extract.py'; RUNNER=ROOT/'.lake/build/bin/c-torture-run'
CASES={
 'qualified':'namespace n { int f(int x){return x+1;} } int main(){return n::f(2)==3?0:1;}',
 'nested':'namespace a { namespace b { int f(){return 1;} } } int main(){return a::b::f()!=1;}',
 'anonymous':'namespace { int f(){return 1;} } int main(){return f()!=1;}',
 'alias':'namespace a { int x=1; } namespace b=a; int main(){return b::x!=1;}',
 'using':'namespace a { int x=1; } using namespace a; int main(){return x!=1;}',
 'empty':'namespace a {} int main(){return 0;}',
}
EXPECTED = {
 'qualified': 'MATCH',
 'nested': 'MATCH',
 'anonymous': 'REFUSE',
 'alias': 'REFUSE',
 'using': 'REFUSE',
 'empty': 'MATCH',
}
def run(c,t=180): return subprocess.run(c,cwd=str(ROOT),capture_output=True,text=True,timeout=t)
def main():
 clang=os.environ.get('LEAN_C_CLANGXX','clang++')
 if not RUNNER.exists(): raise SystemExit('build c-torture-run first')
 with tempfile.TemporaryDirectory(prefix='cpp-namespace-wall-') as d:
  w=Path(d)
  matches = refuses = 0
  for name,src in CASES.items():
   p=w/f'{name}.cpp'; p.write_text(src); native=[]
   for opt,suf in [('-O0','o0'),('-O2','o2'),('-O0','san')]:
    b=w/f'{name}.{suf}'; flags=[clang,'--no-default-config','-std=c++23',opt,'-fno-strict-aliasing']
    if suf=='san': flags += ['-fsanitize=undefined,address','-fno-sanitize-recover=all']
    c=run(flags+[str(p),'-o',str(b)]); 
    if c.returncode: raise SystemExit(name+': compile failed\n'+c.stderr)
    native.append(run([str(b)],30))
   if any(x.returncode != 0 for x in native): raise SystemExit(name+': native disagreement')
   e=w/f'{name}.json'; x=run(['python3',str(EXTRACT),'--lang','c++','-o',str(e),str(p)])
   if x.returncode:
    raise SystemExit(name+': extraction failed\n'+x.stderr)
   m=run([str(RUNNER),'--single',str(e),'4096'])
   observed = 'MATCH' if m.returncode == 0 else 'REFUSE' if m.returncode == 3 and 'unsupported\t' in m.stderr else 'OTHER'
   if observed != EXPECTED[name]:
    raise SystemExit(name+': unexpected model result '+observed+'\n'+m.stdout+m.stderr)
   if observed == 'MATCH': matches += 1
   else: refuses += 1
 print('C++ namespace wall: %d MATCH, %d loud REFUSE; native O0/O2/ASan+UBSan agree' % (matches, refuses))
if __name__=='__main__': raise SystemExit(main())
