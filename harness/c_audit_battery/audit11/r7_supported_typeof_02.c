int f(int n){int a[n+1]; int (*p)[n+1]=&a; __typeof__(&p) q=&p; return sizeof **q==(n+1)*4?0:1;} int main(void){return f(2);}
