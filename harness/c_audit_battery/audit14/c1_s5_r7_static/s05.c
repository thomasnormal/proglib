/* EXPECT 0 */ int f(int a[static 2][3]){return a[0][0] ? 0 : 0;} int main(void){int x[2][3]={1,2,3,4,5,6};return f(x);}
