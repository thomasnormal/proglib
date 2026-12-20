#!/usr/bin/env python3
"""Source-derived C++23 call-expression wall rows."""
from __future__ import print_function
import os, subprocess, tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
EXTRACT=ROOT/'extractors/c/extract.py'; RUNNER=ROOT/'.lake/build/bin/c-torture-run'
CASES=[
 ('direct-call','int f(int x){return x+2;} int main(){return f(3)==5?0:1;}',0,None),
 ('overload-call','int f(int){return 1;} long f(long){return 2;} int main(){return f(3)==1?0:1;}',None,'C++ direct call has no C++ call rule'),
 ('member-call','struct R { int f(int x){return x+1;} }; int main(){R r; return r.f(2)==3?0:1;}',None,'C++ construction semantics are not converted'),
 ('function-pointer-call','int f(int x){return x+1;} int main(){int (*p)(int)=f; return p(2)==3?0:1;}',None,'C++ direct call has no C++ call rule'),
]
def run(c,t=180): return subprocess.run(c,cwd=str(ROOT),capture_output=True,text=True,timeout=t)
def main():
 clang=os.environ.get('LEAN_C_CLANGXX','clang++')
 if not RUNNER.exists(): raise SystemExit('build c-torture-run first')
 matches=[]
 refusals=[]
 hung=[]
 with tempfile.TemporaryDirectory(prefix='cpp-call-wall-') as d:
  w=Path(d)
  for i,(name,src,expected,reason) in enumerate(CASES):
   p=w/f'{i}.cpp'; p.write_text(src); native_hung=False
   for opt,suf in [('-O0','o0'),('-O2','o2'),('-O0','san')]:
    b=w/f'{i}.{suf}'; flags=[clang,'--no-default-config','-std=c++23',opt,'-fno-strict-aliasing']
    if suf=='san': flags += ['-fsanitize=undefined,address','-fno-sanitize-recover=all']
    try:
     c=run(flags+[str(p),'-o',str(b)])
    except subprocess.TimeoutExpired:
     native_hung=True
     break
    if c.returncode: raise SystemExit(name+': compile failed\n'+c.stderr)
    if run([str(b)],30).returncode != 0: raise SystemExit(name+': native disagreement')
   if native_hung:
    hung.append(name)
    continue
   e=w/f'{i}.json'; x=run(['python3',str(EXTRACT),'--lang','c++','-o',str(e),str(p)])
   if x.returncode: raise SystemExit(name+': extraction failed\n'+x.stderr)
   m=run([str(RUNNER),'--single',str(e),'4096'])
   output=m.stdout+m.stderr
   if expected is not None:
    if m.returncode != 0 or f'ok\t{expected}' not in m.stdout: raise SystemExit(name+': expected MATCH\n'+output)
    matches.append(name)
   elif m.returncode != 3 or reason not in output:
    raise SystemExit(name+': expected loud refusal\n'+output)
   else:
    refusals.append(name)
 print('C++ call wall: %d MATCH, %d REFUSE, %d HUNG' % (len(matches),len(refusals),len(hung)))
 if hung: print('no oracle result is claimed for HUNG rows: '+', '.join(hung))
if __name__=='__main__': raise SystemExit(main())
