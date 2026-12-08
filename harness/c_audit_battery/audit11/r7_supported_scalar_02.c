int f(int n){short a[n+1]; return (int)sizeof a==(n+1)*2?0:1;} int main(void){return f(4);}
