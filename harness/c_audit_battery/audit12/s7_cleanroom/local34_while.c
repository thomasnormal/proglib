int main(void){int n=2;int b[2][2]={{136,0},{0,137}};int(*p)[n]=b;int i=0,s=0;while(i<2)s+=p[i][i++];return s;}
