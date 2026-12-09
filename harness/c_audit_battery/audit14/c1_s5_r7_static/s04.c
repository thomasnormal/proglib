/* EXPECT 0 */ int f(const int a[static 2]){return a[0] ? 0 : 0;} int main(void){int x[2]={1,2};return f(x);}
