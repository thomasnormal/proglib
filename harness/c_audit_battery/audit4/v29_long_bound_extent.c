int f(long n) { char v[n]; v[n - 1] = 3; return v[n - 1]; }
int main(void) { return f(70000L); }
