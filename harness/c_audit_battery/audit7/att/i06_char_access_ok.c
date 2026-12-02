/* EXPECT 1. Character access to a VLA's bytes (6.5p7). */
int main(void) { int n = 2; int a[n]; a[0] = 1; a[1] = 0; unsigned char *c = (unsigned char *)a; return c[0] + c[1] + c[2] + c[3]; }
