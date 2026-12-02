/* EXPECT 4. typedef typeof(a) T: no size expression of its own is written. */
int main(void) { int n = 3; int a[n++]; a[0] = 0; typedef typeof(a) T; T b; b[0] = 0; return n; }
