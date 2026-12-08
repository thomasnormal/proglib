int f(int n){typedef int V[n+1][n+2]; V a; return (int)sizeof a==(n+1)*(n+2)*4?0:1;} int main(void){return f(2);}
