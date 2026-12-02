/* f is never called, so its typedef's m++ never runs. main's V is a constant array. Defined: 1. */
int m = 1;
void f(void) { typedef int V[m++]; V x; x[0] = 0; }
int main(void) { typedef int V[3]; V a; a[0] = 0; return m; }
