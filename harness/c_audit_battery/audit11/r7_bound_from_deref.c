int main(void){int n=3; int *p=&n; int a[*p]; return sizeof a==12?0:1;}
