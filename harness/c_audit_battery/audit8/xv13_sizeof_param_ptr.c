/* EXPECT 20 | C17 6.9.1p10: the parameter's size expression n == 5 is evaluated on entry */
int f(int n, int (*p)[n]) { return (int)sizeof(*p); }
int main(void) { int a[2][5]; return f(5, a); }
