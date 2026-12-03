/* EXPECT 6 | C17 6.2.4p3: a static struct keeps its members across calls */
struct C { int hits; int last; };
int f(int v) { static struct C c; c.hits++; c.last = v; return c.hits + c.last; }
int main(void) { f(1); f(2); return f(3); }
