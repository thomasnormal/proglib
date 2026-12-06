/* EXPECT 0 */ int f(void){int n=5; int a[n++]; int b[n++]; return sizeof a == 5*4 && sizeof b == 6*4 ? 0 : 1;} int main(void){return f();}
