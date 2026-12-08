int f(int n){int a[n+1]; {int b[n+2]; if(sizeof b!=(n+2)*4)return 1;} return sizeof a==(n+1)*4?0:1;} int main(void){return f(2);}
