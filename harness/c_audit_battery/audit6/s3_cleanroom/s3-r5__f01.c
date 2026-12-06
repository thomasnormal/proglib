/* EXPECT 0 */ int f(void){int n=3; typedef int V[n+2]; V a; V *p=&a; return sizeof a == (n+2)*4 && sizeof *p == (n+2)*4 ? 0 : 1;} int main(void){return f();}
