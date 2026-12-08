int f(int n){int a[n+1]; typedef __typeof__(&a) P; P p=&a; return sizeof *p==(n+1)*4?0:1;} int main(void){return f(2);}
