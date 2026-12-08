int main(void){int n=2;int b[2][3]={{0},{0,128,0}};int(*p)[n+(n>0)]=b;return p[1][1];}
