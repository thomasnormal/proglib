/* EXPECT 14. _Alignof operand is not evaluated (6.5.3.4p3). */
int main(void) { int n = 1; int a = (int)_Alignof(int[n++]); return n * 10 + a; }
