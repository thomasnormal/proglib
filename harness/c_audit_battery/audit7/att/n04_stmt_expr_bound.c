/* EXPECT 33. GNU statement expression in a bound. */
int main(void) { int n = 1; int a[({ n += 2; n; })]; a[0] = 0; return n * 10 + (int)(sizeof a / 4); }
