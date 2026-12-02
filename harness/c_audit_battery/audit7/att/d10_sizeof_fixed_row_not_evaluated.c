/* EXPECT 12. a[i++] has type int[3]: not evaluated. */
int main(void) { int i = 0; int a[2][3] = {{0}}; int s = (int)sizeof a[i++]; return i * 100 + s; }
