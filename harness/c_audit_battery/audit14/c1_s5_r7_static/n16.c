/* EXPECT 0 */ int f(int a[1][4]){return a[0] ? 0 : 0;} int main(void){int x[1][4]={1,2,3,4};return f(x);}
