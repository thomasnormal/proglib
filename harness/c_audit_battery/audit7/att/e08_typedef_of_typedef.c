/* EXPECT 34. typedef T U[n++] with T a VLA typedef: U's own bound evaluated once at U. 2*3 ints. */
int main(void) { int m = 3, n = 2; typedef int T[m]; typedef T U[n++]; U a; U b; a[0][0] = b[0][0] = 0; return n * 10 + (int)(sizeof a / 4) - 2; }
