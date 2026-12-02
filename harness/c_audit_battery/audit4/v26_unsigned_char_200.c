int f(unsigned char n) { char v[n]; v[n - 1] = 7; return v[n - 1]; }
int main(void) { return f(200); }
