/* EXPECT 0 */ int f(void){int n=3; typedef int V[n+4]; V a; V *p=&a; return sizeof a == (n+4)*4 && sizeof *p == (n+4)*4 ? 0 : 1;} int main(void){return f();}
