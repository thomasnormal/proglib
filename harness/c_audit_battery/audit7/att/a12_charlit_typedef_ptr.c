/* EXPECT 2. Typedef of pointer to VLA; bound with a character literal and n++; evaluated when the typedef is reached (C17 6.7.8p3). */
int main(void) { int n = 1; typedef int (*P)[n++ + 'b' - 'b']; P p = 0; (void)p; return n; }
