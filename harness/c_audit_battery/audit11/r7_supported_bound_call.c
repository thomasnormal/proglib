int g(int n){return n+1;} int f(int n){int a[g(n)]; return sizeof a==(n+1)*4?0:1;} int main(void){return f(2);}
