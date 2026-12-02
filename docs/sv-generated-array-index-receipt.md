# Generated and fixed-array index receipt

The public-safe clean-room fixtures `generated_array_index.sv` and
`default_point_array.sv` both load and run through the ordinary canonical-E
route. The first uses a genvar index to write a fixed unpacked array and then
reads `slot[0]`. The second uses a procedural integer loop to shift a fixed
unpacked array in an edge process and reads `pipe[3]`.

These are source-shaped index and generate nodes under IEEE 1800-2023 §§7.4,
27.4, and 27.5. The ordinary route preserves their parser nodes and does not
unroll the source before semantics. Eight source rows, including reset and
x/z inputs, match E, Icarus Verilog 13.0, and Xcelium Verilog 24.03-s004.

The family is closed in the ls-sv3 generic wall queue. No REAL-BLOCKS count
transition is claimed because these clean-room rows were already admitted at
the current public head.
