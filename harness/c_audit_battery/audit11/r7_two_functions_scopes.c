int f(int n){int a[n];return (int)sizeof a;} int g(int n){int a[n+1];return (int)sizeof a;} int main(void){return f(2)==8&&g(2)==12?0:1;}
