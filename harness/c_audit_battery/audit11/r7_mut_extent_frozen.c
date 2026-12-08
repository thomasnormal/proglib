int f(int n){int a[n+1]; int (*p)[n+1]=&a; n=10; return sizeof *p==12?0:1;} int main(void){return f(2);}
