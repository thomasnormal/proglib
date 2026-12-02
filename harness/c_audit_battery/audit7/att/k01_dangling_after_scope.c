/* EXPECT UB. The VLA's lifetime ends at the end of its block (6.2.4p7). */
int main(void) { int n = 3; int *p; { int a[n]; a[0] = 7; p = a; } return *p; }
