# Real C++ target load table

This table measures the unchanged TinyXML-2 C++23 translation units from the
charter at Clang/LLVM 21.1.8. The initial measurement found probe crashes on
dependent template types. The record-layout and structured-type probes now skip
those parser-owned dependent facts without asking Clang for a concrete layout.
Both translation units reach the extractor's next loud boundaries.

| translation unit | loaded / total | first refusal family | Clang node/type evidence |
| --- | ---: | --- | --- |
| `tinyxml2.cpp` | 0 / 1 | C++ namespace ingestion | `NamespaceDecl` |
| `xmltest.cpp` | 0 / 1 | string literal observation identity | `StringLiteral`, parser offset 10969 |

The aggregate remains **CPP-WALLS 0/2**. The first structured-type wall is
closed by the parser-native dependent-type guards. The source hashes, current
verdicts, and guard details are recorded in
`harness/cpp_real_load_20261204.json`.
