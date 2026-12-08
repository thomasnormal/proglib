int f(int n){int a[n+1][n+2][n+3]; int (*p)[n+2][n+3]=a; return sizeof **p==16?0:1;} int main(void){return f(1);}
