// CLASS: see oracle (bound of a compound-literal type name)
int main(void) { int n = 3; int (*p)[n] = (int (*)[n++]){ 0 }; (void)p; return n; }
