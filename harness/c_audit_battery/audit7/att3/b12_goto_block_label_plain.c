/* EXPECT 24. b11 without any VLA: a label inside a block, jumped to backwards from later in the block. */
int main(void) { int n = 3, s = 0, k = 0;
  { again: s += 12;
    int n = 10; (void)n;
    if (s < 20 && k++ < 5) goto again; }
  return s + n - 3; }
