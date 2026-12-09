/* EXPECT 0 */ int f(int a[2][1]){return a[0] ? 0 : 0;} int main(void){int x[2][1]={1,2};return f(x);}
