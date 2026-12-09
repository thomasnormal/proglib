/* EXPECT 0 */ int f(int n, int a[n+1]){return a[0] ? 0 : 0;} int main(void){int x[3]={1,2,3};return f(2,x);}
