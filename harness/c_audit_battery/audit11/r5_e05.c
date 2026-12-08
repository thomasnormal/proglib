/* EXPECT 0 */ int f(void){int n=3; int a[++n]; int b[++n]; return sizeof a == 4*4 && sizeof b == 5*4 ? 0 : 1;} int main(void){return f();}
