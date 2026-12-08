int f(int n,int a[n+1]); int f(int n,int a[n+1]){return sizeof a==8?0:1;} int main(void){int a[3];return f(2,a);}
