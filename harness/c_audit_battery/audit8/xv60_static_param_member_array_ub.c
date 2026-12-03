/* EXPECT UB | C17 6.7.6.3p7: s.x is an array of 2 elements, [static 3] needs 3 */
struct S { int x[2]; int y; };
int f(int n, int a[static n]) { return a[0]; }
int main(void) { struct S s = { {1, 2}, 3 }; return f(3, s.x); }
