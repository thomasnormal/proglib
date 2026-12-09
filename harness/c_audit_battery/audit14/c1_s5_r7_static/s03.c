/* EXPECT 0 */ int f(int n, int a[static n]){return a[0] ? 0 : 0;} int main(void){int x[3]={1,2,3};return f(3,x);}
