# Package/default-constant differential tests

This receipt exercises the family described in
`docs/sv-family-package-default-constant-design.md`. The ordinary-route
measurement used the audited hierarchical package-constant implementation,
landed publicly as `0cbb9e065` with its proof repair `bf855e721`.

At public head `7eebcae7f`, the same seven-family battery was rerun. It
covered 12 parameter points and 96 ordinary cycles. Icarus Verilog 13.0 and
Xcelium 24.03-s004 matched every ordinary cycle. The first batch encountered
one transient Xcelium timeout at `constant_function_top` N=1. A focused retry
of that fixture completed both N=1 and N=4 with all 32 simulator comparisons
matching, including x/z rows.

The command was run from the repository root with the approved clean-room
fixtures:

```text
TMPDIR=<lane-local>/tmp PATH=<pinned-Icarus> \
python3 harness/sv/batch_receipt.py \
  --cleanroom-dir <cleanroom> \
  --ordinary-timeout 180 --lean-group-size 1 \
  --only package_child_parameter_e package_child_parameter_generate_e \
    package_typed_child_parameter_e package_param_dependent_width_e \
    package_localparam_child_e2 parameterized_constant_cast_e \
    constant_function_top
```

The run used Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium
24.03-s004. All 12 parameter points ran eight ordinary cycles. Every ordinary
cycle matched both simulators, for 96/96 matches per simulator. Each point's
seeded rows include known values plus x and z inputs where the source shape
admits them.

| source shape | points | ordinary cycles | Icarus | Xcelium |
| --- | ---: | ---: | --- | --- |
| package-qualified child default | W=3, W=5 | 16 | MATCH 16/16 | MATCH 16/16 |
| package-qualified child default under generate | USE=0, USE=1 | 16 | MATCH 16/16 | MATCH 16/16 |
| typed package-qualified child default | W=3, W=5 | 16 | MATCH 16/16 | MATCH 16/16 |
| package parameter-dependent packed width | default | 8 | MATCH 8/8 | MATCH 8/8 |
| package localparam child default | W=4 | 8 | MATCH 8/8 | MATCH 8/8 |
| parameter-sized constant cast | N=1, N=4 | 16 | MATCH 16/16 | MATCH 16/16 |
| package constant function in a hierarchical default | N=1, N=4 | 16 | MATCH 16/16 | MATCH 16/16 |

The rows cover package declaration-scope values, per-instance defaults,
forwarded child parameters, parameter-dependent widths, and a package
constant function. The source remains parser-shaped throughout the ordinary
route. No source text is reparsed by the receipt harness. The audited
implementation and its proof repair are both on public master.
