int main(void){int n=2; {typedef int V[n++]; V a; if(sizeof a!=8||n!=3)return 1;} return 0;}
