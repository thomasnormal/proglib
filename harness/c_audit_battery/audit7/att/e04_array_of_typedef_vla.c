/* EXPECT 36. T a[k++]: k++ is evaluated at the declaration; size 2*3*4 = 24. */
int main(void) { int n = 3, k = 2; typedef int T[n]; T a[k++]; a[1][2] = 0; return k * 10 + (int)(sizeof a / 4); }
