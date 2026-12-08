int main(void){int n=2;int b[2][2]={{0},{0,130}};int(*p)[n]=b;int(*q)[n]=p+1;return q[-1][1];}
