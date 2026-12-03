/* EXPECT 24 | C17 6.2.4p7, 6.8p3: re-entering the block re-evaluates the bound */
int main(void) { int n = 1, s = 0; again: { int a[n]; a[0] = 0; s += (int)sizeof a; } if (++n <= 3) goto again; return s; }
