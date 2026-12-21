# Hierarchical parent memory wall

This neutral source-shaped fixture exercises a parent module that declares an
unpacked memory and instantiates a child flip-flop under IEEE 1800-2023
§§7.4.2 and 23.3.2. Slang extracts both modules with no unsupported nodes.

Canonical E currently refuses the `[P_W=8, P_D=4]` hierarchy with
`decl 'mem_q': unpacked array storage outside E (UnpackedDecl:memory)` during
`CoreMemDesign.ofHierarchy`. The refusal is loud because the hierarchy route
passes parent declarations through its scalar-only path before routing memories
into the memory executor.

Icarus Verilog 13.0 passes the four source rows. The child `o_we_q` and parent
memory readback are both checked after each edge. Xcelium 24.03-s004 is run by
the companion checker when available.
