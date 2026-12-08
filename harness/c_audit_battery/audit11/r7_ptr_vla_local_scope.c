int main(void){int n=3; {int a[n]; int (*p)[n]=&a; if(sizeof *p!=12)return 1;} return 0;}
