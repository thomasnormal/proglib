/* EXPECT 24. A VLA typedef per recursive frame. */
int f(int k) { typedef int T[k]; int r = 0; if (k > 1) r = f(k - 1); T a; a[0] = 0; return r + (int)sizeof a; }
int main(void) { return f(3); }
