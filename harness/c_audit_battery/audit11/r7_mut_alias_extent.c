int f(int n){int a[n+2]; int (*p)[n+2]=&a; int (*q)[n+2]=p; return sizeof *q==16?0:1;} int main(void){return f(2);}
