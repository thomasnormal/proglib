int f(int n){int a[n+1][n+2][n+3]; int (*p)[n+2][n+3]=a; return sizeof *p==(n+2)*(n+3)*4 && sizeof **p==(n+3)*4?0:1;} int main(void){return f(1);}
