int main(void){int r=2,c=3; int a[r][c]; int (*p)[c]=a; int (**q)[c]=&p; return sizeof *q==8 && sizeof **q==12?0:1;}
