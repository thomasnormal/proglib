int main(void){int n=2; int a[n]; int (*p)[n]=&a; n=5; return sizeof *p==8?0:1;}
