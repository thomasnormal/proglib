int f(int n){int a[n+1]; int (*p)[n+1]=&a; return sizeof *p==(n+1)*4 && sizeof **p==4?0:1;} int main(void){return f(2);}
