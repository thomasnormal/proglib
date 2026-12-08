int main(void){int n=2;int b[3][2]={{0},{0,110},{0}};int(*p)[n]=b;return (p+1)[1][1];}
