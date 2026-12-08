int main(void){int n=3; int a[n]; int (*p)[n]=&a; int (**q)[n]=&p; return sizeof *q==8 && sizeof **q==12?0:1;}
