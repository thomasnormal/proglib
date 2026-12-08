int n=3,m=4;
int f(int a[(m=5)], int b[n]) { return 0; }
int main(void) { int x[16]={0}; return f(x,x); }
