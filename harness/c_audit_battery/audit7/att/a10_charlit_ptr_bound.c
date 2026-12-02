/* EXPECT 2. Pointer to VLA whose bound contains a character literal and n++; n++ is evaluated (6.8p3). */
int main(void) { int n = 1; int (*p)[n++ + 'a' - 'a'] = 0; (void)p; return n; }
