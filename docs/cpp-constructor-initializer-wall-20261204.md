# C++ constructor-initializer wall

The source-derived C++23 battery covers member, base, delegating, and default
member initialization. Pinned Clang 21.1.8 native O0/O2/ASan+UBSan runs agree
for all four unchanged sources.

The front door reports loud boundaries for every row. Member and default
member initialization reach `C++ construction semantics are not converted`.
Base and delegating initialization refuse earlier with `constructor initializer
lacks a field target`. The measured battery is **4/4 loud boundaries**.
