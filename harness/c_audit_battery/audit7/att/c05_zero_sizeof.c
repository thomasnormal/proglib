/* EXPECT UB. sizeof(int[n]) with n == 0: the size expression is evaluated (6.5.3.4p2) and is 0 (6.7.6.2p5). */
int main(void) { int n = 0; return (int)sizeof(int[n]) + 1; }
