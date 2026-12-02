/* EXPECT 112. The operand *p++ has VLA type, so it is evaluated (6.5.3.4p2): p advances. */
int main(void) { int n = 3; int b[2][3] = {{0}}; int (*p)[n] = b; int s = (int)sizeof *p++; return (p == b + 1) * 100 + s; }
