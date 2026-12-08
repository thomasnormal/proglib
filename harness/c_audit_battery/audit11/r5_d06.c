/* EXPECT 0 */ int f(void){int n=3; int a[n+9]; int b[n+4]; return sizeof a == (n+9)*4 && sizeof b == (n+4)*4 ? 0 : 1;} int main(void){return f();}
