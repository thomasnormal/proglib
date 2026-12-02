struct S { int n; };
int f(struct S s) { char v[s.n]; v[0] = 0; return (int)sizeof v; }
int main(void) { struct S s = {5}; return f(s); }
