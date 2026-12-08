int main(void){int r=2,c=3; int a[r][c]; int (*p)[c]=a; return sizeof *p==12 && sizeof **p==4?0:1;}
