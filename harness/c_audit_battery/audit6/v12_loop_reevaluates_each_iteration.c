/* The declaration is reached three times; n++ runs each time. Defined: 43. */
int main(void) { int n = 1, total = 0; for (int i = 0; i < 3; i++) { int a[n++]; a[0] = i; total += a[0]; } return n * 10 + total; }
