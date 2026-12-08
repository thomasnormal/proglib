int main(void){int n=2; int a[n++]; int (*p)[n-1]=&a; return sizeof *p==8?0:1;}
