int main(void){int n=3;int b[2][3]={{0},{0,0,114}};int(*p)[n]=b;return *(*(p+1)+2);}
