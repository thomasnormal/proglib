/* EXPECT 2. C division truncates: -7 / 2 + 5 == 2 (6.5.5p6). */
int main(void) { int m = -7; int a[m / 2 + 5]; a[0] = 0; return (int)(sizeof a / 4); }
