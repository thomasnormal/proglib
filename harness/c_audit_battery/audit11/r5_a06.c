/* EXPECT 0 */ int f(void){int n=3; int a[n+9]; return sizeof a == (n+9)*4 ? 0 : 1;} int main(void){return f();}
