int f(_Bool b) { char v[b]; v[0] = 0; return (int)sizeof v; }
int main(void) { return f(1); }
