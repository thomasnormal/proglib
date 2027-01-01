# Checking one elaboration point

Run from the repository root with PySlang 11 and the project's Lean toolchain.
Build the observer's imports once. The Python driver starts one Lean process per batch.

```sh
lake build LeanModels.Sv.Ingest2
python3 harness/sv/point_types.py --top flat_cell_indexed_window --point 'P=1;P=2' Examples/system-verilog/sem2/flat_cell_indexed_window/flat_cell_indexed_window.sv
python3 harness/sv/test_point_types.py --live
```

Omit `--point` to test the default. Multiple assignments in one point use commas.
Pass sources in compilation order, with `-I` and `-D` as needed. The default retains procedural
nodes. Use `--plain` for ordinary extraction.

* `--cases path` reads one JSON object per line. Required keys are `top`, `sources` (an ordered
  list of paths) and `params` (integer overrides). Optional keys are `retain`, `includes` and
  `defines`.
* `--public` takes each tracked symbolic sv-0.2 example at its default and the distinct integer
  points listed for its directory and top in cases2.json. The files supply the source list,
  top and retention mode. The driver extracts fresh designs. Use `--manifest path` with
  `--public` to supply the list of envelope paths in an archive without Git.

Each stdout line is a JSON object with the point, source, role, occurrence key and both observations.
The issue number distinguishes repeated diagnostics in a request. A mismatch means the two
observations differ in the indicated role. An incomplete result means the observer could not
establish a unique comparison, including when a route refused. An otherwise clean point emits
nothing. Stderr gives counts for the batch. Exit 1 indicates at least one mismatch. Exit 2
indicates only incomplete results or empty input. Successful nonempty comparisons exit 0.
A process error or missing summary invalidates the run.

## Scope of the first comparison

The Python projection reads Slang's active instance tree at the requested overrides before
specialization deduplication. The driver uses a fresh source manager with the same options as the
point probe, records the buffer contents including include files and macro expansions, and
checks the files again after family extraction. The Lean observer loads that family through
`loadHierString`, `atPoint` and the canonical E instantiator. It reads resolved declaration
and memory widths, signedness, state domains, ordered range endpoints, aggregate fields,
supply initializers and procedural local widths. Source spans identify hoisted locals only
when a single file and a unique declaration span establish the correspondence.

Child parameter evidence uses the hierarchy implementation's own parameter substitution and
generate expansion followed by `given`, `atPoint` and `paramEnvH`. The harness resolves three
internal functions in HierarchyCoreMem at elaboration time. Their names and signatures are
dependencies of this diagnostic. The key contains the full path, including the generated index.
Equal parameter points can have different actuals.

For whole-variable assignments the observer inspects the continuous assignment cache or
applies the existing assignment conversion to a retained procedural RHS. It preserves resize
and squash stages before identity normalization. Direct query results, local constants,
selected ranges, explicit cast chains, direct port endpoints and known port constants have
separate comparisons. A declaration using a query in a bound is checked through its resolved
range. Known port constants and direct query results require a known literal.
Every resize around it must preserve its width. A width change anywhere in
that chain is incomplete, including truncation followed by re-extension.
Two-state conversion preserves a literal containing only zeros and ones.
For nested packed selections the observer uses each dimension's right bound
and element width to locate the selected bits (IEEE 1800-2023 §§7.4 and 11.5.1).
Dynamic indices and selections outside their immediate base are incomplete.
For continuous writes to a single unpacked dimension the checker compares
the declared index label and element width (§§7.4 and 10.3). The loaded
side follows the constant index path of `writeMemoryAssign` and uses the
memory shape. A child output driving a cell must also match its full
instance and port path (§23.3.3). Unresolved indices, duplicate writes
to one label and missing port evidence remain incomplete.
The checker identifies a whole unpacked input by its memory copy source.
It requires one dimension with equal bounds at both ends, as in
`MemState.copyId`. Each declaration is compared separately.
A packed record contributes an innermost range
to the storage shape. Where scalar storage has erased the record layout, each member
is reported as incomplete with Slang's field offset and shape.
An explicit size cast has its own sizing and signing
context (§6.24.1) before any outer assignment conversion (§11.8).

These are structural observations. Runtime paths for functions, storage, casts and scheduling
may use other evaluation steps. Confirm a suspected wrong value with executable rows and
independent simulators. A clean point covers only the observed roles at that point.
The comparison cannot recover every nominal type or expression erased during ingestion.
Examples of incomplete evidence include an aggregate leaf with lost bounds, a retained
local with width alone, multiple possible assignment sites, and an unmapped nested cast.
Missing or ambiguous evidence never supplies a type from the other side.
