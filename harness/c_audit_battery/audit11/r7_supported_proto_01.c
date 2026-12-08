int f(int n,int (*p)[n+1]); int f(int n,int (*p)[n+1]){return sizeof *p==(n+1)*4?0:1;} int main(void){int a[3];return f(2,&a);}
