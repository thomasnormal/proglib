/* EXPECT 0 */ int f(void){int n=3; int a[n+3]; return sizeof a == (n+3)*4 ? 0 : 1;} int main(void){return f();}
