# Real C++ target load table

This table measures the unchanged TinyXML-2 C++23 translation units from the
charter at Clang/LLVM 21.1.8. The plain Clang syntax-only frontend accepts both
files. The shared C++ front door reaches the structured type-layout probe and
then refuses the translation unit after Clang crashes while querying a type
size. The crash is recorded as `EXTRACT`, and no Lean execution or oracle
result is claimed.

| translation unit | loaded / total | first refusal family | Clang node/type evidence |
| --- | ---: | --- | --- |
| `tinyxml2.cpp` | 0 / 1 | structured type-layout probe crash | `ASTContext::getTypeSizeInChars`, expression visitor |
| `xmltest.cpp` | 0 / 1 | structured type-layout probe crash | translation-unit expression visitor |

The aggregate is **CPP-WALLS 0/2**. The first shared architecture family is
structured type and layout observation. The source hashes and exact verdicts
are recorded in `harness/cpp_real_load_20261204.json`.
