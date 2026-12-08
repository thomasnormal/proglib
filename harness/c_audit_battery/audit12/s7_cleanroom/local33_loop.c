int main(void){int n=3;int b[2][3]={{134,0,0},{0,135,0}};int(*p)[n]=b;int s=0;for(int i=0;i<2;i++)s+=p[i][i];return s;}
