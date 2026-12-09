/* EXPECT 0 */ int f(int n, int a[static n][2][2]){return a[0][0][0] ? 0 : 0;} int main(void){int x[2][2][2]={1,2,3,4,5,6,7,8};return f(2,x);}
