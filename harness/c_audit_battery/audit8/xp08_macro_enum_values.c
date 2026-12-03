/* EXPECT 6 | C17 6.7.2.2p3: B = A + 5 from one macro expansion */
#define E(a, b) enum { a, b = a + 5 };
E(A, B)
int main(void) { int m = 1; int x[B + m]; return (int)(sizeof x / sizeof x[0]); }
