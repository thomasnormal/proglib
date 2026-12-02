/* Third iteration declares int a[0]: undefined (6.7.6.2p5). UBSan vla-bound. */
int main(void) { int n = 2, s = 0; while (s < 3) { int a[n--]; a[0] = 1; s += a[0]; } return s; }
