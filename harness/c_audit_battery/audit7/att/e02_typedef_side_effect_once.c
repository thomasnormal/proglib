/* EXPECT 43. */
int main(void) { int n = 3; typedef int T[n++]; T a; T b; a[0] = b[0] = 0; return n * 10 + (int)(sizeof b / 4); }
