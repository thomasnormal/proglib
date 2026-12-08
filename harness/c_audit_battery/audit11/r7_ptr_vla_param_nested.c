int f(int n,int (**p)[n]){return (int)sizeof **p;} int main(void){int a[3]; int (*p)[3]=&a; return f(3,&p)==12?0:1;}
