int main(void){int total=0; for(int n=2;n<4;n++){int a[n]; total += (int)sizeof a;} return total==20?0:1;}
