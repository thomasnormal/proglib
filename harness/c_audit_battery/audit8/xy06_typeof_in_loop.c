/* EXPECT 123 | C23 6.7.2.5, 6.8p3 */
int main(void) { int s = 0; for (int n = 1; n <= 3; n++) { int a[n]; __typeof__(a) b; s = s * 10 + (int)(sizeof b / sizeof b[0]); } return s; }
