// CLASS: unspecified 6.7.7.3p? (size expression not affecting sizeof result: evaluation unspecified)
int main(void) { int n = 3; unsigned long s = sizeof(int (*)[n++]); return n + (int)(s - 8); }
