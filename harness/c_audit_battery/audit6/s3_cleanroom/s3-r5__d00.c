/* EXPECT 0 */ int f(void){int n=3; int a[n+1]; int b[n+2]; return sizeof a == (n+1)*4 && sizeof b == (n+2)*4 ? 0 : 1;} int main(void){return f();}
