/* k += 1 makes k == 0 and the bound 0: undefined (6.7.6.2p5). */
int main(void) { unsigned char k = 255; int (*p)[k += 1] = 0; (void)p; return k; }
