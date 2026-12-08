int f(int n){int a[n+1]; int r=sizeof a; {int n=4; int b[n+1]; r+=(int)sizeof b;} return r==32?0:1;} int main(void){return f(2);}
