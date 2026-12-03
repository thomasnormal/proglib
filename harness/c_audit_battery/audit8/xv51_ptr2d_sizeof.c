/* EXPECT 252 | C17 6.5.3.4p2: sizeof *q == 24, sizeof **q == 12 */
int main(void) { int n = 3, m = 2; int buf[6] = {0}; int (*q)[m][n] = (int (*)[m][n])buf; return (int)sizeof *q * 10 + (int)sizeof **q; }
