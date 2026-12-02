/* EXPECT 42. typedef int T[++n] reached 3 times; two objects per reach share the bound. */
int main(void) { int n = 0, s = 0; for (int i = 0; i < 3; i++) { typedef int T[++n]; T a; T b; a[0] = b[0] = 0; s += (int)(sizeof a + sizeof b); } return s / 4 + n * 10; }
