/* EXPECT 24. After the backward goto, the inner n is not in scope at sizeof; the bound is the outer n. */
int main(void) { int n = 3, s = 0;
  { again: s += (int)sizeof(int[n]);
    int n = 10; (void)n;
    if (s < 20) goto again; }
  return s; }
