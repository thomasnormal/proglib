int f(int n){typedef int V[n+1]; V a; return (int)sizeof a==(n+1)*4?0:1;} int main(void){return f(2);}
