int main(void){int n=4; int a[n]; int (*p)[n]=&a; return sizeof *p==16 && sizeof **p==4?0:1;}
