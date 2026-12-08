int main(void){int n=3; int a[n]; typedef __typeof__(&a) P; P p=&a; return sizeof *p==12?0:1;}
