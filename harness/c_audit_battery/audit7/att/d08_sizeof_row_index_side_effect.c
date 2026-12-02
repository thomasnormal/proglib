/* EXPECT 112. sizeof a[i++] with a VLA row type: operand evaluated, i becomes 1. */
int main(void) { int n = 2, m = 3, i = 0; int a[n][m]; a[0][0] = 0; int s = (int)sizeof a[i++]; return i * 100 + s; }
