int f(int n){int a[n+1],b[n+3]; int (*p)[n+1]=&a; int (*q)[n+3]=&b; return sizeof *p==12 && sizeof *q==20?0:1;} int main(void){return f(2);}
