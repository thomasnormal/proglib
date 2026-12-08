int main(void){int a[4]; int (*p)[4]=&a; return sizeof a==16 && sizeof *p==16?0:1;}
