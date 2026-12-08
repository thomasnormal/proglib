int f(int n){int a[n+1]; int *p=a; return sizeof p[1]==4?0:1;} int main(void){return f(3);}
