/* EXPECT 0 */ int f(void){int n=3; int a[n+5]; return sizeof a == (n+5)*4 ? 0 : 1;} int main(void){return f();}
