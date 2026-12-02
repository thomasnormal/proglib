/* EXPECT 24. sizeof(int[n]) inside a block with a backward goto, no shadowing. */
int main(void) { int n = 3, s = 0, k = 0;
  { again: s += (int)sizeof(int[n]);
    if (s < 20 && k++ < 5) goto again; }
  return s; }
