/* EXPECT 0 */ int f(void){int n=3; int a[n+2]; int (*p)[n+2] = &a; return sizeof *p == (n+2)*4 && sizeof **p == 4 ? 0 : 1;} int main(void){return f();}
