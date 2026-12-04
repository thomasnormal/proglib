# Canonical E generated child memory

This source-shaped receipt exercises a generated child instance with unpacked storage under IEEE 1800-2023 §§23.2.2 and 23.3.3. The ordinary canonical-E hierarchy route currently refuses during `PDesign.instantiateE2` with `genvar 'g' of generate block 'gen' is unbound`; the exact refusal is pinned in Lean. Icarus Verilog 13.0 and Xcelium 24.03-s004 each supply the startup row `i=0 q=xxxx`. Later persistent-write rows remain outside this receipt.
