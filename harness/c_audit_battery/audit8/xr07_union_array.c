/* EXPECT 7 | C17 6.5.2.3 */
union U { int i; short s; };
int main(void) { union U a[2]; a[1].i = 7; return a[1].i; }
