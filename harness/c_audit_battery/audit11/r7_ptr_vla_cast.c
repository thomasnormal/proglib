int main(void){int n=3; int a[n]; int (*p)[n]=(int (*)[n])&a; return sizeof *p==12?0:1;}
