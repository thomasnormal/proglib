# C++ namespace wall

The source-derived C++23 namespace battery covers a qualified function,
nested namespace, anonymous namespace, namespace alias, using-directive, and
empty namespace. Pinned Clang 21.1.8 native O0/O2/ASan+UBSan runs agree for all
six unchanged sources.

The shared front door reports the parser boundary `C++ namespace declarations
are not converted` for every row. The measured result is **6/6 REFUSE**. No
C++ semantic definition or theorem changed, and no oracle result is claimed
beyond the native agreement checks.
