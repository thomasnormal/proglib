union U{int x;};int main(void){int n=2;union U b[2][2];b[1][1].x=123;union U(*p)[n]=b;return p[1][1].x;}
