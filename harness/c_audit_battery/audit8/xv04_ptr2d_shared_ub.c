/* EXPECT UB | C17 6.8p4 (C23 6.8.1p4): size expressions of one VM type are unsequenced, two writes of n (6.5p2); the orders give 80 or 72 */
int main(void) { int n = 2; int buf[24] = {0}; int (*p)[n *= 2][n += 1] = (void *)buf; return (int)sizeof *p; }
