# Package parameter-dependent packed width

The source-shaped `KEY` parameter keeps its packed width `[WIDTH-1:0]` while
the package binder resolves `WIDTH` in declaration order. This exercises IEEE
1800-2023 §§6.20.2 and 26.3 without replacing the qualified reference with a
literal during ingestion.
