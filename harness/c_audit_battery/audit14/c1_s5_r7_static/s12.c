/* EXPECT 0 */ int f(short a[static 2]){return a[0] ? 0 : 0;} int main(void){short x[2]={1,2};return f(x);}
