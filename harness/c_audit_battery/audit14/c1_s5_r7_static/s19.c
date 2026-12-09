/* EXPECT 0 */ int f(_Bool a[static 2]){return a[0] ? 0 : 0;} int main(void){_Bool x[2]={1,0};return f(x);}
