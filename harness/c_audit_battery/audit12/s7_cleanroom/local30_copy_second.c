int main(void){int n=2;int b[2][2]={{0},{0,131}};int(*p)[n]=b;int(*q)[n]=p+1;return q[0][1];}
