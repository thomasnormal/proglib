/* EXPECT 9. Pointer to VLA of struct, member through it. */
struct S { int x, y; };
int main(void) { int n = 2; struct S a[n]; struct S (*p)[n] = &a; (*p)[1].y = 9; return a[1].y; }
