/* EXPECT UB | C17 6.8p4, 6.5p2: unsequenced read and write of n in one declarator; the orders give 16 or 24 */
int main(void) { int n = 2; int buf[8] = {0}; int (*p)[n][n++] = (void *)buf; return (int)sizeof *p; }
