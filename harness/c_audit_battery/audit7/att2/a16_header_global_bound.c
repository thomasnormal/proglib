int g = 5;
#include <getopt.h>
int main(void) { int a[optind]; a[0] = 0; return (int)sizeof a; }
/* EXPECT 4. optind is 1 at program start (POSIX getopt); the bound is optind, declared in a system header. */
