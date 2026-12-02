int f(int *p) { char v[*p]; v[0] = 0; return (int)sizeof v; }
int main(void) { int n = 4; return f(&n); }
