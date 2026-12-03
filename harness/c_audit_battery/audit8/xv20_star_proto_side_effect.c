/* EXPECT 4 | C17 6.9.1p10: the definition's size expression n++ is evaluated on entry */
int f(int, int a[*]);
int f(int n, int a[n++]) { (void)a; return n; }
int main(void) { int b[4] = {0}; return f(3, b); }
