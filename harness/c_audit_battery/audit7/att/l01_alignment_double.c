/* EXPECT 1. A VLA of double is suitably aligned. */
#include <stdint.h>
int main(void) { int n = 3; double a[n]; a[0] = 0; return ((uintptr_t)a % _Alignof(double)) == 0; }
