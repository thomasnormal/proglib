int f(unsigned n) { char v[n]; v[0] = 0; return (int)sizeof v; }
int main(void) { return f(7u); }
