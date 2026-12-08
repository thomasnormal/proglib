int main(void){int n=4;int b[2][4]={{0}};int(*p)[n]=b;return (int)(&p[1][0]-&p[0][0]);}
