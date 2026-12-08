int main(void){int n=2;int b[3][2]={{0}};int(*p)[n]=b;int(*q)[n]=p+2;return (int)(q-p);}
