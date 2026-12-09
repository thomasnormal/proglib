/* EXPECT 0 */ int f(int n, int a[static 2][n]){return a[0] ? 0 : 0;} int main(void){int x[2][3]={1,2,3,4,5,6};return f(3,x);}
