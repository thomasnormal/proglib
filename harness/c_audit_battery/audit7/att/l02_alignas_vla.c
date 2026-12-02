/* EXPECT 1. */
#include <stdint.h>
int main(void) { int n = 3; _Alignas(32) char a[n]; a[0] = 0; return ((uintptr_t)a % 32) == 0; }
