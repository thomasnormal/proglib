/* EXPECT 23. m++ and n++ touch different objects: defined. a is int[1][1]. */
int main(void) { int m = 1, n = 1; int a[m++][n++]; a[0][0] = 0; return m * 10 + n + (int)(sizeof a / 4); }
