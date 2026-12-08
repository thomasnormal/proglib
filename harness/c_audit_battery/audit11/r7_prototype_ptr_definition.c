int f(int n,int (*p)[n]); int f(int n,int (*p)[n]){return (int)sizeof *p;} int main(void){int a[3]; return f(3,&a)==12?0:1;}
