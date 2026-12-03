/* EXPECT 28 | C17 6.2.1p4, 6.7.2.3: the inner struct S is a distinct type with its own layout */
struct S { int a; } s1;
int main(void) { struct S { char c; int b[3]; } s2; s2.b[2] = 7; s1.a = 5; return (int)sizeof s2 + s1.a + s2.b[2]; }
