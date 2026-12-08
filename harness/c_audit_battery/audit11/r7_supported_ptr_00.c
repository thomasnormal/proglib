int f(int n){int a[n+1]; int *p=a; return sizeof *p==4 && sizeof p==8?0:1;} int main(void){return f(2);}
