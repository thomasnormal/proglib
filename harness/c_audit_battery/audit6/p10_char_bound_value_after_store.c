/* the value of k = 300 is the value of k after the store: (unsigned char)300 == 44; n == 44. Defined: 44. */
int main(void) { unsigned char k = 0; int n = 0; int (*p)[n = (k = 300)] = 0; (void)p; return n; }
