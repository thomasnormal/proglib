/* EXPECT 0 */ int f(int a[static 8]){return a[0] ? 0 : 0;} int main(void){int x[8]={1,2,3,4,5,6,7,8};return f(x);}
