struct Guard { int *p; Guard(int *q):p(q){} ~Guard(){++*p;} }; int main(){int n=0; { Guard g(&n); return n; } }
