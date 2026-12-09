/* EXPECT 0 */ int f(int a[static 1][4]){return a[0] ? 0 : 0;} int main(void){int x[1][4]={1,2,3,4};return f(x);}
