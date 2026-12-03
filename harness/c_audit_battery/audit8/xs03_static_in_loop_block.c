/* EXPECT 75 | C17 6.2.4p3, 6.8p3: reaching the declaration does not re-initialize a static */
int f(void) { int s = 0; for (int i = 0; i < 3; i++) { static int k = 10; s += k++; } return s; }
int main(void) { int a = f(); return a + f(); }
