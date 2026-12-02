// CLASS: defined=3 (generic controlling expression not evaluated)
int main(void) { int n = 3; return _Generic((int (*)[n++])0, default: 0) + n; }
