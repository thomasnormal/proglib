/* EXPECT 0 */ int f(int a[static 0]){return a[0] ? 0 : 0;} int main(void){int x[1]={1};return f(x);}
