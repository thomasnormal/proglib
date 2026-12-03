/* EXPECT 12 | C23 6.7.2.5p4 (GNU doc likewise): a VM operand is evaluated, i++ once */
int main(void) { int n = 2; int buf[3][2] = {{0}}; int (*p)[n] = buf; int i = 0; __typeof__(p[i++]) c; return i * 10 + (int)(sizeof c / sizeof c[0]); }
