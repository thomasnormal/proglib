/* EXPECT 0 */ int f(void){int n=3; int a[n+11][2]; return sizeof a == (n+11)*8 && sizeof a[0] == 8 && sizeof a[0][0] == 4 ? 0 : 1;} int main(void){return f();}
