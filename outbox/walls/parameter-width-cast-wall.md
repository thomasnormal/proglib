# Parameter-dependent sized-cast admission wall

Date: 2026-12-20

The neutral source `setB/parameter-width-cast.sv` declares a packed width
from parameter `W` and initializes a same-width localparam with the
source-shaped sized cast `W'(1)`. The approved Slang extractor regenerated the
envelope successfully on the current lane head. The ordinary
`refusal_census.py ordinary` probe and a direct `load_design_sv2` probe did not
complete within bounded 20-second runs under the shared-load gate. The neutral
current-master receipt for this same source records the loader differential as

```
localparam 'one': unsupported node
'ConversionExpression:parameter-dependent-width' in a constant context
```

This remains a bounded admission wall for a legal constant expression under
IEEE 1800-2023 §§6.24.1 and 11.2.1. The source-shaped parameter width must be
resolved in the constant-expression evaluator. No canonical-E result is
claimed from the timed-out probes.

Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) accepted the unmodified source
with `W=8` and produced these rows:

```
ROW known0 a=00000000 b=00000001
ROW ones   a=11111111 b=00000000
ROW alt_a  a=01010101 b=01010110
ROW alt_b  a=10101010 b=10101011
ROW x      a=xxxx0000 b=xxxxxxxx
ROW z      a=zzzz0000 b=xxxxxxxx
```

The pinned Xcelium 24.03-s004 version was observed from the approved gate, but
its probe could not acquire a simulator slot during this bounded item. No
Xcelium runtime row or simulator agreement is claimed.
