int main(void){int a[4]; int *p=a; return sizeof *p==4 && sizeof p==8?0:1;}
