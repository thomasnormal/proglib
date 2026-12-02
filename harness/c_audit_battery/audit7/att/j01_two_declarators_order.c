/* EXPECT 32. Declarators are evaluated in order (6.8p3): a gets 1, b gets 2, n ends 3. */
int main(void) { int n = 1; int a[n++], b[n++]; a[0] = b[0] = 0; return n * 10 + (int)(sizeof b / 4); }
