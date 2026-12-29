# Nested unpacked aggregate member

This fixture exercises an indexed member path through a field containing an unpacked array of packed records. The ordinary extractor retains `state.words[i].value` as an `AggregateMember` path, and canonical E resolves the unsigned index under IEEE 1800-2023 §§6.8 and 11.8.

The aggregate starts unknown, so the known-index rows `i=0` and `i=1` both produce `xxxx`. An unknown index remains a named refusal because aggregate resolution does not choose an index for x or z.

The envelope was generated with

```text
python3 extractors/sv/extract.py --top member_nested_repro member_nested_e.sv -o member_nested_e.sv.json
```
