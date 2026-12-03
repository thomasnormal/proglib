/* EXPECT CE | C17 6.8.4.2p2: case label inside the scope of a VM identifier, switch not */
int main(void) { int n = 2, k = 1; switch (k) { int a[n]; case 1: return 1; } return 0; }
