/* EXPECT CE | C17 6.8.6.1p1: goto into the scope of a VM identifier */
int main(void) { int n = 2; goto inside; { int a[n]; inside: a[0] = 0; return a[0]; } }
