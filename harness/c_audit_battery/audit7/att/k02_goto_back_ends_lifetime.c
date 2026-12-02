/* EXPECT UB. Jumping back before the VLA declaration ends its lifetime (6.2.4p7). */
int main(void) { int n = 2, k = 0, *p = 0;
again:;
  int a[n];
  if (k) return *p;
  a[0] = 5; p = a; k = 1;
  goto again; }
