/* EXPECT 47. */
int main(void) { int x = 2, y = 3, z = 4; int a[x][y][z]; a[1][2][3] = 23; return a[1][2][3] + (int)(sizeof a / 4); }
