int f(int n) { typedef char T[n]; n = 7; T v; v[0] = 0; return (int)sizeof v; }
int main(void) { return f(3); }
