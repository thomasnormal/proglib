// CLASS: defined=3 (alignof operand not evaluated)
int main(void) { int n = 3; int a = (int)_Alignof(int[n++]); return n + a - 4; }
