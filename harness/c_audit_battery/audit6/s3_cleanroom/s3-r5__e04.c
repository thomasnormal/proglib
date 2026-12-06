/* EXPECT 0 */ int f(void){int n=2; int a[++n]; int b[++n]; return sizeof a == 3*4 && sizeof b == 4*4 ? 0 : 1;} int main(void){return f();}
