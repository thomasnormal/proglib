/* EXPECT 2. Bound contains sizeof(int) and n++. */
int main(void) { int n = 1; int (*p)[n++ * (int)sizeof(int)] = 0; (void)p; return n; }
