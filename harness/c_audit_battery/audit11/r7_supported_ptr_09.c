int f(int n){int a[n+1][n+2]; int (*p)[n+2]=a; int (**q)[n+2]=&p; return sizeof **q==(n+2)*4?0:1;} int main(void){return f(2);}
