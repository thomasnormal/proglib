# Parameter-width topology

The source-shaped parameterized counter is acyclic for symbolic `D` and `AW`.
`cnt_structure` proves the clocked profile through `sv_structure`; the
concrete point `D=8, AW=3` also reports `topoC = true` and its four-row trace
matches both pinned simulators.

This is the clean-room `clocked_param_width_topo` repro. The symbolic proof
now exercises the parameter-dependent width normalization in the clocked
tactic files.

The current receipt covers the wall packet's parameter-sized vector topology
case. Concrete E and both pinned simulators agree at `D=8, AW=3`.
