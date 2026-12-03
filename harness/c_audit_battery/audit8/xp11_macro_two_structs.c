/* EXPECT 88 | C17 6.7.2.1: two record types from one macro expansion keep their own layouts */
#define TWO struct A { int a; }; struct B { char c[3]; int b; };
TWO
int main(void) { struct B v; v.b = 4; return (int)sizeof(struct A) + (int)sizeof(struct B) * 10 + v.b; }
