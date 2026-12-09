/* EXPECT 0 */ int f(int a[static 2]){return a[0] ? 0 : 0;} int main(void){int x[2]={7,8};return f(x);}
