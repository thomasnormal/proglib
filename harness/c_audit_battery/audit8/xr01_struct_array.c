/* EXPECT 34 | C17 6.7.9, 6.5.2.1 */
struct P { int x, y; };
int main(void) { struct P a[2] = {{1, 2}, {3, 4}}; return a[1].x * 10 + a[1].y; }
