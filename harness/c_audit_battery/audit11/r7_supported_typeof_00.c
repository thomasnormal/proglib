int f(int n){int a[n+1]; __typeof__(a) b; return sizeof b==(n+1)*4?0:1;} int main(void){return f(2);}
