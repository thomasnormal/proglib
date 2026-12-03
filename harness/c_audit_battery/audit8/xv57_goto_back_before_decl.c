/* EXPECT 36 | C17 6.2.4p7: jumping back before the declaration ends the VLA's lifetime; each reach re-evaluates */
int main(void) { int n = 2, s = 0; { int k = 0; again:; int a[n + k]; a[0] = 0; s += (int)sizeof a; if (++k < 3) goto again; } return s; }
