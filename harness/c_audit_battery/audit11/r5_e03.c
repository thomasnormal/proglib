/* EXPECT 0 */ int f(void){int n=6; int a[n++]; int b[n++]; return sizeof a == 6*4 && sizeof b == 7*4 ? 0 : 1;} int main(void){return f();}
