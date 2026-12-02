/* EXPECT 12. sizeof *p for int (*p)[n]: the VLA type's size was fixed when p's declaration was reached. */
int main(void) { int n = 3; int b[3] = {0}; int (*p)[n] = &b; n = 50; return (int)sizeof *p; }
