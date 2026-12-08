int f(int n){int a[(n++,n+1)]; return (int)sizeof a==(n)*4?0:1;} int main(void){return f(2);}
