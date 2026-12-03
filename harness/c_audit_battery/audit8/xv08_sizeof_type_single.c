/* EXPECT 19 | C17 6.5.3.4p2: the VLA type operand's size expression is evaluated */
int main(void) { int n = 2; int s = (int)sizeof(int[n++][2]); return s + n; }
