/* 6.5.3.4p2: the operand of sizeof has VLA type, so it is evaluated: n becomes 4, size 12. Defined: 43. */
int main(void) { int n = 3; int s = (int)sizeof(int[n++]); return n * 10 + s / 4; }
