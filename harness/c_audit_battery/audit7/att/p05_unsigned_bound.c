/* EXPECT 16. Unsigned arithmetic in a bound (audit-6 p22 as an object). */
int main(void) { unsigned u = 0; int a[(u - 1u) / 0x10000000u + 1u]; a[0] = 0; return (int)(sizeof a / 4); }
