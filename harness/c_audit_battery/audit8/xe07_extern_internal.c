/* EXPECT 4 | C17 6.2.2p4: the extern takes the internal linkage of the visible file-scope x */
static int x = 4;
int main(void) { extern int x; return x; }
