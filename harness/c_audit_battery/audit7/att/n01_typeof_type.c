/* EXPECT 43. typeof(int[n++]) evaluates its size expression. */
int main(void) { int n = 3; typeof(int[n++]) a; a[0] = 0; return n * 10 + (int)(sizeof a / 4); }
