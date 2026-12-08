struct S{int x;};int main(void){int n=2;struct S b[2][2]={{{0},{0}},{{0},{122}}};struct S(*p)[n]=b;return p[1][1].x;}
