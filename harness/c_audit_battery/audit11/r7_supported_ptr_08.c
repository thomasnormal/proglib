int f(int n){int a[n+1][n+2]; int (*p)[n+2]=a; return sizeof *p==(n+2)*4 && sizeof **p==4?0:1;} int main(void){return f(2);}
