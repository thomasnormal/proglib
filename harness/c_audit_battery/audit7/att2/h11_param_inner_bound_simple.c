/* EXPECT 4. Inner bound m++ of a pointer-to-VLA parameter is evaluated on entry (C17 6.9.1p10). */
int f(int m, int (*a)[m++]) { (void)a; return m; }
int main(void) { int b[2][3] = {{0}}; return f(3, b); }
