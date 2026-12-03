/* EXPECT 6 | C17 6.8.6.1, 6.2.4p7: jumping out of the VLA's scope */
int main(void) { int s = 0; for (int n = 1; n < 10; n++) { int a[n]; a[n - 1] = n; s += a[n - 1]; if (s > 5) goto done; } done: return s; }
