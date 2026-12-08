int main(void){int n=2; {int a[n+1]; if(sizeof a!=12)return 1;} int b[n+2]; return sizeof b==16?0:1;}
