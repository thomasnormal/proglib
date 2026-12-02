/* EXPECT 12. Library call in a bound. */
#include <string.h>
int main(void) { const char *s = "abc"; int a[strlen(s)]; a[0] = 0; return (int)sizeof a; }
