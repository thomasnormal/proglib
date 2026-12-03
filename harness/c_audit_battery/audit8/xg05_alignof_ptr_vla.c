/* EXPECT 10 | C17 6.5.3.4p3: the _Alignof operand is not evaluated */
int main(void) { int n = 2; int s = (int)_Alignof(int (*)[n++]); return s + n; }
