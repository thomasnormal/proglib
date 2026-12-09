/* EXPECT 0 */ int f(int a[1]){return a[0] ? 0 : 0;} int main(void){int x[1]={1};return f(x);}
