int f(int n){int a[(n+1)+2]; return (int)sizeof a==(n+3)*4?0:1;} int main(void){return f(2);}
