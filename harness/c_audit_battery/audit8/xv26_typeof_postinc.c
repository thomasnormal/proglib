/* EXPECT 41 | C23 6.7.2.5: typeof(a) does not re-run a's size expression */
int main(void) { int n = 3; int a[n++]; a[0] = 0; __typeof__(a) b; b[0] = 1; return n * 10 + b[0]; }
