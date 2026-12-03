/* EXPECT 59 | C17 6.2.2p4, 6.2.1p4: the extern writes the file-scope x; the local x is unchanged */
int x = 1;
int get(void) { return x; }
int main(void) { int x = 5; { extern int x; x = 9; } return x * 10 + get(); }
