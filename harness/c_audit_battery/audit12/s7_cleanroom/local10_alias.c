int main(void){int n=3;int b[2][3]={{0},{0,0,115}};int(*p)[n]=b;int(*q)[n]=p;return q[1][2];}
