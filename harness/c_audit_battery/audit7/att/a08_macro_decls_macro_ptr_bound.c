/* EXPECT 23. Pointer to VLA, bound n++ through a macro; m and n declared by one macro. n becomes 4: 2*10 + ... m stays 2. return m*10 + n - 1 = 23. */
#define DECL int m = 2, n = 3;
#define B (n++ + m * 0)
int main(void) { DECL int (*p)[B] = 0; (void)p; return m * 10 + n - 1; }
