/* EXPECT UB. Typedef bound evaluated to 0 when reached (6.7.8p3 with 6.7.6.2p5). */
int main(void) { int n = 0; typedef int T[n]; return 1; }
