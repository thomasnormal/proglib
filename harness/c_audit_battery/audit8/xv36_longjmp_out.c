/* EXPECT 7 | C17 7.13.2.1: longjmp out of a function with a VLA */
#include <setjmp.h>
static jmp_buf jb;
static void f(int n) { int a[n]; a[0] = n; longjmp(jb, a[0]); }
int main(void) { int r = setjmp(jb); if (r) return r; f(7); return 0; }
