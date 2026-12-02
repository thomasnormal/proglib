// CLASS: defined=4
int main(void) { int n = 3; int (*p)[({ n++; 3; })] = 0; (void)p; return n; }
