struct S { int n; } s={3};
int f(int a[(s.n=5)], int b[s.n]) { return 0; }
int main(void) { int x[16]={0}; return f(x,x); }
