/* EXPECT 2. Cast to pointer to VLA, bound with character literal and n++. */
int main(void) { int n = 1; int b[4] = {0}; void *v = (int (*)[n++ + 'a' - 'a'])b; (void)v; return n; }
