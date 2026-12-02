/* EXPECT 4. typeof(a) names a's type; a's size expression n++ is not re-evaluated. */
int main(void) { int n = 3; int a[n++]; a[0] = 0; typeof(a) b; b[0] = 0; return n; }
