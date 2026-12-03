/* EXPECT 16 | C17 6.9.1p10: entry evaluates n++ once; *p has 3 elements */
int f(int n, int (*p)[n++]) { return (int)sizeof(*p) + n; }
int main(void) { int a[2][3]; return f(3, a); }
