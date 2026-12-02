/* EXPECT 25. A VLA per recursive frame. */
int f(int k) { int a[k]; a[k - 1] = k; if (k > 1) f(k - 1); return (int)sizeof a + a[k - 1]; }
int main(void) { return f(5); }
