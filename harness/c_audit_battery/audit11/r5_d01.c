/* EXPECT 0 */ int f(void){int n=3; int a[n+2]; int b[n+4]; return sizeof a == (n+2)*4 && sizeof b == (n+4)*4 ? 0 : 1;} int main(void){return f();}
