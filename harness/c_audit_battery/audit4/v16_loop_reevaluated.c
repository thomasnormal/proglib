int f(void) { int s = 0; for (int k = 1; k <= 3; k++) { char v[k]; v[0] = 0; s += (int)sizeof v; } return s; }
int main(void) { return f(); }
