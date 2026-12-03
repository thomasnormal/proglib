/* EXPECT UB | C17 6.5p2: the size expression reads n, the other operand writes n */
int main(void) { int n = 1; int r = (int)sizeof(int[n]) + n++; return r * 10 + n; }
