/* EXPECT 5 | C17 6.9.2p2: f reads the one object through the first declaration */
int x;
int f(void) { return x; }
int x = 5;
int main(void) { return f(); }
