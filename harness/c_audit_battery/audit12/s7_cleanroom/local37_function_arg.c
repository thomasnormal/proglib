int take(int n,int(*p)[n]){return p[0][0];}int main(void){int n=2;int b[1][2]={{141,0}};int(*p)[n]=b;return take(n,p);}
