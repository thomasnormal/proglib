int f(int n){int a[n+1]; int (*p)[n+1]=&a; int (**q)[n+1]=&p; return sizeof *q==8 && sizeof **q==(n+1)*4?0:1;} int main(void){return f(2);}
