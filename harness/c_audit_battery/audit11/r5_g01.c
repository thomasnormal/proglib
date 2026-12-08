/* EXPECT 0 */ int f(void){int n=3; int a[n+2][2]; int (*p)[2]=a; return sizeof a == (n+2)*8 && sizeof *p == 8 && sizeof **p == 4 ? 0 : 1;} int main(void){return f();}
