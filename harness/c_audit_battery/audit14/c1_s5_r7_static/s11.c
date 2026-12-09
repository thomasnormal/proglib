/* EXPECT 0 */ int f(unsigned a[static 3]){return a[0] ? 0 : 0;} int main(void){unsigned x[3]={1,2,3};return f(x);}
