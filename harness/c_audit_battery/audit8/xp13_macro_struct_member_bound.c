/* EXPECT 20 | C17 6.5.2.3: member bound through a record declared in a two-record macro expansion */
#define TWO struct A { char x; }; struct B { char c[3]; int n; };
TWO
int main(void) { struct B v = { {0}, 5 }; int a[v.n]; return (int)sizeof a; }
