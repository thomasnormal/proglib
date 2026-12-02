/* EXPECT CE. goto into the scope of a VLA: constraint violation 6.8.6.1p1. */
int main(void) { int n = 2; goto inside; { int a[n]; inside: a[0] = 1; return a[0]; } }
