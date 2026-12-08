/* EXPECT 0 */ int f(void){int n=3; int a[n+1]; return sizeof a == (n+1)*4 ? 0 : 1;} int main(void){return f();}
