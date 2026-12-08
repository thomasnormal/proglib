int main(void){int n=2; int a[(n++,4)]; return sizeof a == 16 ? 0 : 1;}
