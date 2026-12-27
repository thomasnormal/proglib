# Primitive instances — repricing boundary

The symbolic envelope admits scalar, no-delay `and`, `or`, `xor`, `xnor`,
`nand`, `nor`, `buf`, and `not` gates through the source-shaped primitive case
when their output target is a net. The six n-input gates accept one or more
scalar inputs, while `buf` and `not` accept one scalar input. Other gate, switch, and pull primitive
instances remain `PrimitiveInstanceSymbol:PrimitiveInstance`. The existing
scalar and packed evaluators describe values and procedural stores; they do
not describe a continuous primitive driver.

The boundary follows IEEE 1800-2017 §28, **Gate-level primitives**, whose
output-terminal rule requires a primitive output to drive a net, together with
§6.5, **Nets and variables**, which separates net drivers from variable
storage. The extractor therefore checks Slang's `SymbolKind.Net` on the
source-shaped output target before any implicit scalar conversion.

## Why primitives remain a boundary

Gate and switch primitives continuously drive nets. Their outputs observe
four-state inputs, drive strengths and optional inertial delays; `bufif` and
`notif` additionally turn a driver off. MOS and tran families propagate or
reduce strength through bidirectional paths. Pullup and pulldown provide
implicit drivers even when no procedural assignment occurs. Multiple drivers
resolve on the net, and a delayed transition enters the scheduler's timed
update path.

Rewriting a no-delay gate as a binary expression would still lose net-driver
resolution, high impedance and source-to-destination update behavior. A
primitive array and a generate-created primitive add elaborated instance
storage, while strength and delay forms require further metadata. No second
scheduler or fake scalar assignment is introduced to make these cases appear
pure.

The current admission therefore stays explicit:

* procedural scalar/packed assignments and the existing continuous-assignment
  boundaries retain their current contracts;
* scalar, no-delay, single-output truth-table gates use the clause-28 tables
  when the output target is a net, as required for their continuous primitive
  driver; the six n-input gates fold one or more inputs. Variable targets such
  as `output logic y` remain `PrimitiveInstanceSymbol:non-net-output`, and
  multiple outputs remain a named refusal until the retained primitive node
  can represent the output list;
* other built-in primitive gates, conditional gates, switches, pull sources and
  primitive arrays remain `PrimitiveInstanceSymbol:PrimitiveInstance`; and
* a future primitive rung must first supply driver storage, four-state
  resolution, strength and delay publication through the existing scheduler.

## 2026-10-21 census and decision

After the primitive-array extractor fix, the fresh 22,043-path census records
`PrimitiveInstanceSymbol:PrimitiveInstance` in **1,153** files: **583** are
primitive-only and **570** co-occur with another wall. The repricer walks the
frontend's concrete primitive instances in the 583 sole files and finds **811**
instances:

| primitive family | instances |
|---|---:|
| logic gates (`and/or/xor/xnor/nand/nor/not/buf`) | 392 |
| conditional gates (`bufif`/`notif`) | 121 |
| MOS switches (`nmos/pmos/cmos/rcmos/rnmos/rpmos`) | 146 |
| tran switches (`tran`/`rtran`, conditional variants) | 78 |
| pull sources (`pullup/pulldown`) | 74 |

The rows include **120** instances with a delay and **691** without, plus
primitive arrays and generate-created instances. The admitted scalar,
no-delay truth-table gates are independently evaluable in the current store.
Conditional gates, switches, pull sources, arrays, delays, strengths, and
non-scalar terminals remain loud until a scheduler-facing driver representation
exists.
Reproduce
the table with:

```text
python3.9 extractors/sv/primitive_reprice.py \
  --corpus /path/to/sv-tests-2/tests
```

The instrument reads each source in process and writes no envelope beside the
corpus. Its primitive-shape counts are telemetry, not a new driver model. The
extractor now classifies primitive-array elements directly, so these rows no
longer become `ExtractorInternal:AttributeError` failures.
