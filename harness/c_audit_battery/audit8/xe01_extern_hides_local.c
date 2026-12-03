/* EXPECT 3 | C17 6.2.2p4: block-scope extern x denotes the file-scope x */
int x = 3;
int main(void) { int x = 7; { extern int x; return x; } }
