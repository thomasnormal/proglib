int main(void){int x=2,y=3,z=4; int a[x][y][z]; return sizeof a==96 && sizeof a[0]==48 && sizeof a[0][0]==16?0:1;}
