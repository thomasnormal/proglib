/* g's typedef is never reached (g is not called); main's V is int[2]. Defined: 1. */
int m = 1;
void g(void) { typedef int (*V)[m++]; V x = 0; (void)x; }
int main(void) { typedef int (*V)[2]; V a = 0; (void)a; return m; }
