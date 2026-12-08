int main(void){int n=2; int a[n++]; return sizeof a == 8 && n==3 ? 0 : 1;}
