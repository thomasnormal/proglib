/* Bound s.n++ == 2, s.n becomes 3. Defined: 34. */
struct S { int n; };
int main(void) { struct S s = { 2 }; int a[s.n++]; a[1] = 4; return s.n * 10 + a[1]; }
