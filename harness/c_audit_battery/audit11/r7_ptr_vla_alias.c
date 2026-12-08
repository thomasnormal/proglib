int main(void){int n=5; int a[n]; int (*p)[n]=&a; int (*q)[n]=p; return sizeof *q==20?0:1;}
