/* EXPECT 43 | C23 6.7.2.5: a VM type-name operand is evaluated once */
int main(void) { int n = 3; __typeof__(int[n++]) b; b[0] = 0; return n * 10 + (int)(sizeof b / sizeof b[0]); }
