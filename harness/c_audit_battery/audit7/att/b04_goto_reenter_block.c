/* EXPECT 24. goto backwards re-enters a block; the VLA is re-evaluated. */
int main(void) { int n = 1, s = 0;
again: { int a[n]; a[0] = 0; s += (int)sizeof a; }
  if (++n <= 3) goto again;
  return s; }
