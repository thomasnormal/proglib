/* EXPECT 5. Same with the read of n first. */
int main(void) { int n = 5; int r = n; r += _Generic((int (*)[n++])0, default: 0); return r; }
