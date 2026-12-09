/* EXPECT 0 */ int f(long a[static 2]){return a[0] ? 0 : 0;} int main(void){long x[2]={1,2};return f(x);}
