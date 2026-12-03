/* EXPECT 13 | C17 6.7.2.2p3: implicit values P=0, Q=1, R=2 from one macro expansion */
#define TRIPLE enum { P, Q, R };
TRIPLE
int main(void) { int m = 1; int x[R + m]; int y[P + m]; return (int)(sizeof x / sizeof x[0]) * 4 + (int)(sizeof y / sizeof y[0]); }
