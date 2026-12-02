/* k += 1 stores 0 into the unsigned char and the bound's value is 0: undefined (6.7.6.2p5). UBSan vla-bound. */
int main(void) { unsigned char k = 255; int a[k += 1]; (void)a; return k; }
