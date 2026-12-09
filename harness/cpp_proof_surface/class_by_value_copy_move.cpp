struct Box { int x; Box(int v):x(v){} Box(const Box& other):x(other.x+1){} Box(Box&& other):x(other.x+2){} }; int main() { Box b(3); Box c(b); return c.x; }
