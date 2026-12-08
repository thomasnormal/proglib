int main(void){int n=3; int a[n]; int *p=a; return sizeof *p==4 && sizeof p==8?0:1;}
