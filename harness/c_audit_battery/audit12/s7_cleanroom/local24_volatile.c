int main(void){int n=2;volatile int b[2][2]={{0},{0,125}};volatile int(*p)[n]=b;return p[1][1];}
