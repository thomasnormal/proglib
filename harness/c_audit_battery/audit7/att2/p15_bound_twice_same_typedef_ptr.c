/* EXPECT 2. Typedef of pointer to VLA with n++ used twice in declarations: evaluated once at the typedef. */
int main(void) { int n = 1; typedef int (*P)[n++]; P a = 0, b = 0; (void)a; (void)b; return n; }
