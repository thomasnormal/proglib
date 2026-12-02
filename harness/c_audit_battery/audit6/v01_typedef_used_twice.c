/* 6.7.8p3: the typedef's size expression is evaluated once, when the typedef is reached; V a; V b; do not re-evaluate it. Defined: 4. */
int main(void) { int n = 3; typedef int V[n++]; V a; V b; a[0] = 0; b[0] = 0; return n; }
