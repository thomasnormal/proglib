# Parameter-sized unpacked array port

This clean-room source exercises the IEEE 1800-2023 §23.3.3 connection of a parameter-sized one-rank unpacked input array across a child instance. The ordinary canonical-E route currently refuses the parameterized instance with `decl 'data': unpacked array storage outside E (UnpackedDecl:memory)`; the exact refusal is pinned in Lean. Icarus Verilog 13.0 and Xcelium 24.03-s004 still supply ten known, x, and z rows for `N=2` and `N=3`, with no canonical-E value result claimed.
