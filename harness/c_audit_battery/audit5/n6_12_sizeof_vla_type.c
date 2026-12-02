// CLASS: defined=4 (operand is a VLA type: evaluated, 6.5.4.4p2)
int main(void) { int n = 3; unsigned long s = sizeof(int[n++]); return n + (int)(s - 12); }
