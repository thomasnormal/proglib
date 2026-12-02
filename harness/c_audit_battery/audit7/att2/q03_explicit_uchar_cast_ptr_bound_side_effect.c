/* EXPECT 1. Pointer form with a side effect: (unsigned char)(k += 44) where k == 256 gives 44; k becomes 300. */
int main(void) { int k = 256; int (*p)[(unsigned char)(k += 44)] = 0; (void)p; return k == 300; }
