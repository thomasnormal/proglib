int main(void){int n=2;int b[2][2]={{0},{0,140}};int(*p)[n]=b;void*q=p;return ((int(*)[n])q)[1][1];}
