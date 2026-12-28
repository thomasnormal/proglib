# Parameter-sized unpacked array port

This clean-room source exercises the IEEE 1800-2023 §23.3.3 connection of a parameter-sized one-rank unpacked input array across a child instance. The ordinary canonical-E route admits the parameterized instance through the canonical hierarchy memory path, and the Lean agreement check pins that successful result. Icarus Verilog 13.0 and Xcelium 24.03-s004 supply ten known, x, and z rows for `N=2` and `N=3`.
