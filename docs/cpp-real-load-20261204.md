# Real C++ target load table

This table measures the unchanged TinyXML-2 C++23 translation units from the
charter at Clang/LLVM 21.1.8. The dependent-type probe guards and the header
literal provenance guard now let both files reach their next loud boundaries.

| translation unit | loaded / total | first refusal family | Clang node/type evidence |
| --- | ---: | --- | --- |
| `tinyxml2.cpp` | 0 / 1 | C++ namespace ingestion | `NamespaceDecl` |
| `xmltest.cpp` | 0 / 1 | C++ constructor initializer ingestion | constructor initializer without a field target |

The aggregate remains **CPP-WALLS 0/2**. The first structured-type wall and
header `StringLiteral` offset wall are closed. The source hashes and current
verdicts are recorded in `harness/cpp_real_load_20261204.json`.
