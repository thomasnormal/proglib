# C++ constructor-initializer wall

The source-derived C++23 battery covers member, base, delegating, and default
member initialization. Pinned Clang 21.1.8 native O0/O2/ASan+UBSan runs agree
for all four unchanged sources.

The member-initializer row is admitted and matches the native zero result.
Base and delegating initialization remain parser-owned extraction boundaries,
reported as `C++ base constructor initializer is not converted` and `C++
delegating constructor initializer is not converted`. Default-member
initialization remains a model refusal, reported as `C++ default member
initialization is not converted`. The measured battery is **1 MATCH, 2 EXTRACT,
and 1 REFUSE**. The member row follows C++23 N4950 [class.base.init], while the
default-member row remains outside the converted [class.mem] initialization
path.
