# Packed selects in time-zero assignments

This clean-room source exercises packed-struct member bit and part-select
targets in an `initial` block under IEEE 1800-2023 §§7.2 and 11.5.1.  The
approved Slang extractor preserves both targets as parser-native packed select
nodes; canonical E routes them through the existing scalar window writer.
Concatenation and unpacked-memory initial targets remain loud refusals.

Canonical E produces `index_y=x` and `range_y=01`, matching Icarus Verilog
13.0 and Xcelium 24.03-s004.

Regenerate the checked-in envelope with:

```text
python3 extractors/sv/extract.py --top initial_packed_select_e \
  --retain-proc-rewrites \
  -o Examples/system-verilog/sem2/initial_packed_select_e/initial_packed_select_e.sv.json \
  Examples/system-verilog/sem2/initial_packed_select_e/initial_packed_select_e.sv
```
