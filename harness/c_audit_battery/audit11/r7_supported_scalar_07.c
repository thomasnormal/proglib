int f(int n){int a[n+1][n+2]; return (int)sizeof a==(n+1)*(n+2)*4 && (int)sizeof a[0]==(n+2)*4?0:1;} int main(void){return f(2);}
