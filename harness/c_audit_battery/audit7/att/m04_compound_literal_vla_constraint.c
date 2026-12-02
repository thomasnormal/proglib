/* EXPECT CE. Compound literal of VLA type (6.5.2.5p1). */
int main(void) { int n = 3; int *p = (int[n]){1, 2, 3}; return p[0]; }
