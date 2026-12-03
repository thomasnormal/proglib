/* EXPECT 13 | C17 6.5.3.4p2: p[i++] has VLA type, the operand is evaluated */
int main(void) { int n = 3; int buf[2][3] = {{0}}; int (*p)[n] = buf; int i = 0; int s = (int)sizeof(p[i++]); return s + i; }
