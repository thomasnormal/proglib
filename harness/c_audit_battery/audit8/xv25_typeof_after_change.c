/* EXPECT 12 | GNU typeof; C23 6.7.2.5: the type is a's type, size fixed at a's declarator */
int main(void) { int n = 3; int a[n]; n = 9; __typeof__(a) b; return (int)sizeof b; }
