int main(void){int n=2,m=3; typedef int V[n][m]; V a; return sizeof a==24 && sizeof a[0]==12?0:1;}
