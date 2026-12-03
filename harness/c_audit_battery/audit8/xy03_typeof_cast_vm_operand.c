/* EXPECT 32 | C23 6.7.2.5p4: the VM operand is evaluated once; c has 2 elements */
int main(void) { int n = 2; int buf[4] = {0}; __typeof__(*(int (*)[n++])buf) c; return n * 10 + (int)(sizeof c / sizeof c[0]); }
