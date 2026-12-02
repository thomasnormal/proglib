# Edge-child instance receipt

The source-shaped `edge_child_instance.sv` fixture is admitted through the
ordinary canonical-E hierarchy route. The parent keeps the child instance and
its `always_ff @(posedge clk)` process, connects the three ports, and reads
the child's registered output through the parent assignment.

The current receipt contains eight source rows, including the first cycle and
x/z data, matching E, Icarus Verilog 13.0, and Xcelium Verilog 24.03-s004.
The instance and port nodes remain source-shaped under IEEE 1800-2023 §§23.2,
23.3, and 23.3.3. No child body was flattened in the extractor.

This closes the generic edge-child wall in the ls-sv3 queue. No REAL-BLOCKS
count transition is claimed because the fixture was already admitted at the
current public head.
