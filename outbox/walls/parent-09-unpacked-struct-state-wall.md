# Unpacked struct state wall

Date: 2026-12-20

The neutral source `parent_09_own_range_cast_and_unpacked_agg.sv` combines a
parameter-sized packed range and explicit cast with a typedef'd unpacked struct
state updated by an edge process. The approved Slang extractor succeeds and
retains the source-shaped typedef and state declaration. The current ordinary
route refuses with

```
{"construct":"TypeAliasType:TypeAlias","function":"PDesign.instantiate","message":"typedef struct { logic [KW-1:0] tag; logic v; } st_t;","stage":"ordinary"}
{"construct":"Instantiation:E:unsupported","function":"PDesign.instantiateE2","message":"decl 'st_q': unrecoverable packed dimensions","stage":"ordinary"}
```

This is an admission wall under IEEE 1800-2023 §§6.24.1 (sized casts), 7.2.2
(unpacked structures), and 23.3 (module hierarchy). No canonical output is
claimed because the unpacked struct state cannot be represented by the current
E declaration evaluator.

The simulator probes were run on the unmodified source at `N=4` with initial,
known, x, and z inputs. Icarus Verilog 13.0
(`s20250103-64-gdad78d525`) rejects the source with `sorry: Unpacked structs
not supported`, so it has no runtime rows. Xcelium 24.03-s004 parses the
modules but did not complete elaboration and simulation within the bounded
probe. Its log stops while building the design hierarchy, so no Xcelium value
row is claimed.

The next implementation step is source-shaped support for unpacked struct
state and its packed members, followed by bounded simulator rows.
