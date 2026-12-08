int f(void){int a[3]; int (*p)[3]=&a; return sizeof *p==12?0:1;} int main(void){return f();}
