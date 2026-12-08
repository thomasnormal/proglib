int n=3,m=4; int *pn=&n;
int f(int a[((*pn)=5)], int b[n]) { return 0; }
int main(void) { int x[16]={0}; return f(x,x); }
