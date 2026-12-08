/* EXPECT 0 */ int f(void){int n=3; int a[n+11]; int (*p)[n+11] = &a; return sizeof *p == (n+11)*4 && sizeof **p == 4 ? 0 : 1;} int main(void){return f();}
