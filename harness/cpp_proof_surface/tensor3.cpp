#include <vector>
struct Shape3 { std::vector<unsigned> dims; };
struct Tensor3 { Shape3 shape; std::vector<float> values; };
struct Config3 { unsigned mode; };
float element(const Config3& c, const Tensor3& t) { return c.mode ? t.values[0] : t.values[0]; }
int main() { return int(element(Config3{1}, Tensor3{Shape3{{1, 1, 1}}, {2.0f}})); }
