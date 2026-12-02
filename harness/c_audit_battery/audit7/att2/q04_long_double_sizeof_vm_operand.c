/* EXPECT 16. sizeof of a long double expression whose operand mentions a VM cast: no static ABI size from the probe; x86-64 long double is 16 bytes. */
int main(void) { int n = 2; return (int)sizeof(((int (*)[++n])0 == 0) + 0.0L); }
