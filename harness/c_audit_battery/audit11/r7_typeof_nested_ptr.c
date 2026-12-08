int main(void){int n=3; int a[n]; int (*p)[n]=&a; __typeof__(&p) q=&p; return sizeof **q==12?0:1;}
