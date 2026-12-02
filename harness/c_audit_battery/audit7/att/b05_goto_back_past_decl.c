/* EXPECT 24. goto backwards to before a VLA declaration in the same block (allowed; 6.8.6.1p1 forbids only jumping INTO the scope). */
int main(void) { int n = 1, s = 0;
again:;
  int a[n]; a[0] = 0; s += (int)sizeof a;
  if (++n <= 3) goto again;
  return s; }
