int main(void){int n=2;int b[2][2]={{0,112},{0,0}};int(*p)[n]=b;return (*p++)[1];}
