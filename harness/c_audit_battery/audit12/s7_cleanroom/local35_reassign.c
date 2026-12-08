int main(void){int n=2;int a[1][2]={{138,0}},b[1][2]={{139,0}};int(*p)[n]=a;p=b;return p[0][0]+1;}
