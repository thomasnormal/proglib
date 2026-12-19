#!/usr/bin/env python3
"""Source-derived C++ front-door rows that must refuse unsupported facts."""

from __future__ import print_function

import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / "tools" / "leanc"

CASES = [
    ("namespace-dynamic-init", "namespace n { int seed(){return 42;} int x=seed(); } int main(){return n::x; }"),
    ("extern-c-dynamic-init", 'int seed(){return 42;} extern "C" { int x=seed(); } int main(){return x; }'),
    ("namespace-abs", "namespace my { int abs(int x){return x < 0 ? -x : x;} } int main(){return my::abs(-97);}"),
    ("template-abs", "template<class T> T abs(T x){return x < 0 ? -x : x;} int main(){return abs(-103);}"),
    ("static-member-global-name", "int n=1; struct S { static int n; }; int S::n=2; int main(){return n*10+S::n;}"),
    ("local-static-dynamic-init", "int seed(){return 1;} int f(){static int k=seed(); return k;} int main(){return f();}"),
    ("local-static-read-after-global", "int g=5; int f(){static int k=g; return k;} int main(){g=7; return f();}"),
    ("constructor-attribute", "int counter=0; __attribute__((constructor)) static void init(){counter=42;} int main(){return counter;}"),
    ("cleanup-attribute", "void done(int *p){} int main(){__attribute__((cleanup(done))) int x=7; return x;}"),
    ("destructor-attribute", "__attribute__((destructor)) static void fini(){} int main(){return 0;}"),
    ("constructor-priority", "int counter=0; __attribute__((constructor(101))) static void a(){counter+=1;} __attribute__((constructor(102))) static void b(){counter+=11;} int main(){return counter;}"),
    ("reference-parameter", "void inc(int &r){r++;} int main(){int x=1; inc(x); return x;}", "REFUSE"),
    ("reference-local", "int main(){int x=1; int &r=x; r=5; return x; }", "REFUSE"),
    ("reference-return", "int g; int &get(){return g;} int main(){get()=4; return g; }"),
    ("enum-class-underlying", "enum class E : unsigned char { A = 200 }; int main(){return static_cast<int>(E::A)-190;}", "REFUSE"),
    ("static-cast-integer", "int main(){unsigned x=7; return static_cast<int>(x+5);}", "REFUSE"),
    ("functional-cast-integer", "int main(){unsigned x=7; return int(x+5);}", "REFUSE"),
    ("admitted-function-call", "int h(unsigned x){return int(x+1);} int main(){return h(4)-5;}", "REFUSE"),
    ("postfix-in-value", "int main(){unsigned u=3; unsigned v=u++|1; return int(v+u)-7;}", "REFUSE"),
    ("static-constexpr-member-read", "struct S{static constexpr unsigned k=7;}; int main(){return int(S::k)-7;}"),
    ("struct-reference-parameter", "struct R{unsigned x,y;}; unsigned f(R &r){return r.x+r.y;} int main(){R r{3,5}; return f(r)-8;}", "REFUSE"),
    ("const-struct-reference", "struct R{unsigned x,y;}; unsigned f(const R &r){return r.x+r.y;} int main(){R r{3,5}; return f(r)-8;}"),
    ("pointer-parameter", "unsigned f(const unsigned *p){return p[0];} int main(){unsigned x=7; return f(&x)-7;}", "REFUSE"),
    ("void-pointer-parameter", "unsigned f(void *p){return *(unsigned*)p;} int main(){unsigned x=7; return f(&x)-7;}", "REFUSE"),
    ("noinline-attribute", "__attribute__((noinline)) int f(int x){return x+1;} int main(){return f(4)-5;}", "MATCH"),
    ("unlikely-statement-attribute", "int main(){int x=3; if(x) [[unlikely]] return 0; return 1;}", "MATCH"),
    ("always-inline-attribute", "__attribute__((always_inline)) inline int f(int x){return x+1;} int main(){return f(4)-5;}", "MATCH"),
    ("cold-attribute", "__attribute__((cold)) int f(int x){return x+1;} int main(){return f(4)-5;}", "MATCH"),
    ("void-early-return", "void f(unsigned &a,unsigned b){if(a<b)return;a=a-b;} int main(){unsigned a=3; f(a,5); return a-3;}", "REFUSE"),
    ("sizeof-typedef", "typedef unsigned U; int main(){return int(sizeof(U))-4;}", "REFUSE"),
    ("conditional-expression", "int main(){unsigned a=1,b=2; return (a==b?3u:4u)-4;}", "MATCH"),
    ("logical-not", "int main(){unsigned a=0; return (!a)-1;}", "MATCH"),
    ("const-local-object", "int main(){const unsigned x=7; return int(x)-7;}", "REFUSE"),
    ("constexpr-local-object", "int main(){constexpr unsigned x=7; return int(x)-7;}", "REFUSE"),
    ("const-data-member", "struct S{const unsigned v=7;}; int main(){S s; return int(s.v)-7;}"),
    ("nested-plain-struct", "struct O{struct I{unsigned v;}; I i;}; int main(){O o{{7}}; return o.i.v-7;}"),
    ("member-array-reference", "struct O{unsigned a[2];}; int main(){O o{{1,2}}; unsigned &r=o.a[1]; return r-2;}"),
    ("local-array-reference", "int main(){unsigned a[2]={1,2}; unsigned &r=a[1]; return r-2;}"),
    ("void-pointer-return", "void *f(void *p){return p;} int main(){unsigned x=7; return *(unsigned*)f(&x)-7;}", "REFUSE"),
    ("pointer-return", "unsigned *f(unsigned *p){return p;} int main(){unsigned x=7; return *f(&x)-7;}", "REFUSE"),
    ("function-pointer-call", "int h(int x){return x+1;} int main(){int (*p)(int)=h; return p(4)-5;}", "REFUSE"),
    ("constexpr-function", "constexpr int f(int x){return x*x;} int main(){return f(4)-16;}", "MATCH"),
    ("for-declaration", "int main(){unsigned n=0; for(unsigned i=0;i<3;i++) n+=i; return n-3;}", "MATCH"),
    ("bool-arithmetic", "int main(){bool b=true; int x=b+b; return x;}", "MATCH"),
    ("nullptr-bool", "int main(){int *p=nullptr; bool b=(p==nullptr); return b+true;}", "MATCH"),
    ("static-member-function", "struct S{static int abs(int x){return x+100;}}; int main(){return S::abs(-3);}", "REFUSE"),
    ("cpp-inline-function", "inline int h(int x){return x+1;} int main(){return h(4);}", "MATCH"),
    ("resolved-overload", "int f(int){return 10;} long f(long){return 20;} int main(){return f(1);}", "REFUSE"),
    ("destructor-scope-exit", "int g=0; struct D{int v; ~D(){g=7;}}; int main(){{D d{1}; (void)d.v;} return g;}"),
    ("global-constructor-side-effect", "int counter=0; struct Init{Init(){counter=42;}}; Init init_obj; int main(){return counter;}"),
    ("enum-static-cast-range", "enum E{A=1,B=2}; int main(){E e=static_cast<E>(5); return e;}", "REFUSE"),
    ("union-inactive-member", "union U{int i; float f;}; int main(){U u; u.f=1.0f; return u.i==1065353216;}"),
    ("plain-class-this", "struct S{int v; int get(){return v;}}; int main(){S s; s.v=3; return s.get();}", "REFUSE"),
    ("class-constructor-member", "class C{int v; public: C(int x):v(x){} int get() const{return v;}}; int main(){C c(9); return c.get();}", "REFUSE"),
    ("default-member-initializer", "struct S{int a=5; int b;}; int main(){S s{.b=2}; return s.a*10+s.b;}", "REFUSE"),
    ("local-array-object", "int main(){unsigned a[4]={0,0,0,0}; unsigned i=2; a[i]=5; return a[i];}", "REFUSE"),
    ("local-struct-object", "struct R{unsigned x,y;}; int main(){R r{}; r.x=3; r.y=5; return r.x+r.y;}", "REFUSE"),
    ("class-member-write", "struct C{int v; void set(int x){v=x;}}; int main(){C c; c.set(7); return c.v;}", "REFUSE"),
    ("local-static-constant", "int f(int x){static const int k=16; return x+k;} int main(){return f(3);}", "MATCH"),
    ("member-name-collision", "int get(){return 1;} struct S{int get(){return 3;}}; int main(){S s; return s.get();}", "REFUSE"),
    ("audit-static-member-object-eval", "struct A{static int f(int x){return x;}}; A a[2]; int i=0; int main(){return a[i++].f(4)*10+i-41;}", "REFUSE"),
    ("audit-static-member-pointer-eval", "struct A{static int f(int x){return x;}}; A a[1]; A *p=a; int n=0; A *get(){++n; return p;} int main(){return get()->f(1)*10+n-21;}", "REFUSE"),
    ("audit-member-call-sequencing", "struct S{int v; int bump(){v=5; return 0;}}; int main(){S s{1}; return s.v+s.bump();}", "REFUSE"),
    ("audit-reference-alias-sequencing", "int main(){int x=1; int &a=x; int &b=x; return a+++b;}", "REFUSE"),
    ("audit-cast-enum-range", "enum E{A=1,B=2}; int main(){E e=(E)5; return (int)e;}", "REFUSE"),
    ("audit-cpp-shift-negative", "int main(){int x=-1; return -(x<<1);}", "REFUSE"),
    ("audit-cpp-assignment-sequencing", "int main(){int i=1; i=i++ + 1; return i;}", "REFUSE"),
    ("audit-cpp-static-cast", "int main(){unsigned x=7; return static_cast<int>(x+5)-12;}", "REFUSE"),
    ("audit-cpp-reference-parameter", "int inc(int &x){return ++x;} int main(){int x=2; return inc(x)-3;}", "REFUSE"),
    ("audit-cpp-default-member-init", "struct S{int x=5;}; int main(){S s; return s.x-5;}", "REFUSE"),
    ("audit-cpp-const-object", "int main(){const int x=5; return x-5;}", "MATCH"),
]


def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    with tempfile.TemporaryDirectory(prefix="cpp-door-") as directory:
        work = Path(directory)
        for index, case in enumerate(CASES):
            name, source = case[:2]
            expected = case[2] if len(case) == 3 else "REFUSE"
            path = work / (str(index) + ".cpp")
            path.write_text(source, encoding="utf-8")
            executable = work / (str(index) + ".native")
            compiled = subprocess.run(
                [clang, "--no-default-config", "-std=c++23", "-O0", path, "-o", executable],
                capture_output=True, text=True, timeout=90)
            if compiled.returncode:
                raise SystemExit(name + ": native compile failed\n" + compiled.stderr)
            result = subprocess.run(
                [str(LEANC), "--lang", "c++", str(path), "--cache", str(work / "cache"),
                 "--fuel", "4096", "--compare", "--json"],
                cwd=str(ROOT), capture_output=True, text=True, timeout=120)
            expected_codes = (0,) if expected == "MATCH" else (2, 3)
            if result.returncode not in expected_codes:
                raise SystemExit(name + ": unexpected front-door verdict\n" + result.stdout + result.stderr)
    matches = sum(case[2] == "MATCH" for case in CASES if len(case) > 2)
    refusals = len(CASES) - matches
    print("C++ door rows: %d MATCH and %d loud REFUSE, native Clang compilation succeeds" %
          (matches, refusals))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
