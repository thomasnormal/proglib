/* the declaration is reached three times. Defined: 4. */
int main(void) { int n = 1; for (int i = 0; i < 3; i++) { int (*p)[n++] = 0; (void)p; } return n; }
