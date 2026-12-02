/* EXPECT 24. p11 with an iteration cap: after the backward goto the bound is the outer n (3). */
int main(void) { int n = 3, s = 0, k = 0;
  { again: s += (int)sizeof(int[n]);
    int n = 10; (void)n;
    if (s < 20 && k++ < 5) goto again; }
  return s; }
