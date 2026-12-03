/* EXPECT 5 | C17 6.5.6p8 */
struct P { int x; };
int main(void) { struct P a[3]; struct P *p = a; p[2].x = 5; return (p + 2)->x; }
