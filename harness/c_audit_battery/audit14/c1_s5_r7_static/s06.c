/* EXPECT 0 */ int f(int n, int a[static n][3]){return a[0][0] ? 0 : 0;} int main(void){int x[2][3]={1,2,3,4,5,6};return f(2,x);}
