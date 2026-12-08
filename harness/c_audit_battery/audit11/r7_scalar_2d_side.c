int main(void){int r=2,c=3; int a[r++][c++]; return sizeof a==24 && r==3 && c==4?0:1;}
