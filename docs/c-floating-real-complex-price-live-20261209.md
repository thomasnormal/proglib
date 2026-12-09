# Live floating-real-to-complex cast wall price

The next ranked C1 wall is one parser-native `FloatingRealToComplex` cast. The
unchanged source `20020227-1.c` has SHA-256
`22863853a7e0bbad256eaa0e42f32684ff4fd585c1cc37d10d0a6b14c6db1388`. Clang
21.1.8 and GCC run it at C23/C2x `-O0` and `-O2` with exit status zero, and
Clang ASan plus UBSan exits zero without a diagnostic. The model extracts it
then refuses `castKind 'FloatingRealToComplex'`.

The row uses GNU `__complex__ float`, a packed record, and a real-to-complex
assignment. The conversion is outside the strict C23 profile currently
implemented. C23 complex arithmetic and representation require exact real and
imaginary component semantics, and the packed aggregate adds parser-native
layout and alignment obligations. A native success does not justify replacing
that cast with a two-state approximation.

No semantic change or survey flip is claimed. A future extension needs a
parser-native complex value model, real-to-complex conversion rules, packed
aggregate alignment rows, and a conservativity proof for scalar float paths.
