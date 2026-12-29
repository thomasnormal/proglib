# Typed named unpacked aggregate member

This fixture exercises an indexed member path through a package typedef for an unpacked array of unpacked structs. The ordinary extractor retains the aggregate declaration and the canonical E route evaluates unsigned indices with the source expression's signedness under IEEE 1800-2023 §§6.8 and 11.8.

The agreement rows use `i=0` and `i=1`. The aggregate is uninitialized, so both outputs are `xxxx`. An unknown index remains a named refusal because aggregate resolution for unknown unpacked indices is not modeled yet.

The envelope was generated with

```text
python3 extractors/sv/extract.py --top typed_named_value_repro typed_named_value_e.sv -o typed_named_value_e.sv.json
```
