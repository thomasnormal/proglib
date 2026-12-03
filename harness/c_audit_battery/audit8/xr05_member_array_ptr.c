/* EXPECT 3 | C17 6.5.6p8 */
struct S { int a[3]; };
int main(void) { struct S s = {{1, 2, 3}}; int *p = s.a; return p[2]; }
