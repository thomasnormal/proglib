int main(void){int n=3;int b[2][3]={{0},{0,0,116}};int(*p)[n]=b;int(*q)[n]=p+1;return (*q)[2];}
