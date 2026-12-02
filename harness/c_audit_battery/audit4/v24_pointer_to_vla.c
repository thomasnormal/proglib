int f(int n) { int (*p)[n]; int a[2][4]; p = a; return (int)sizeof *p; }
int main(void) { return f(4); }
