/* EXPECT 3. The controlling expression of a generic selection is not evaluated (6.5.1.1p3): n++ in its cast type does not run. (audit-5 n6_18) */
int main(void) { int n = 3; return _Generic((int (*)[n++])0, default: 0) + n; }
