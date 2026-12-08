int main(void){int x=2,y=3,z=4; int a[x][y][z]; int (*p)[y][z]=a; return sizeof *p==48 && sizeof **p==16?0:1;}
