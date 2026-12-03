/* EXPECT 13 | C17 6.5.1.1p3: the controlling expression is not evaluated */
int main(void) { int n = 3; int r = _Generic((int (*)[n++])0, default: 1); return r * 10 + n; }
