# F1 hierarchy on the canonical E memory route

This note defines the memory-route boundary for module instances and their
connections under IEEE 1800-2023 §§23.2, 23.2.2, 23.3, 23.3.3, 27.4, and
27.5. An instance remains an instance node in the elaborated design. The
loader composes instance nodes and does not flatten source text or replace a
child by a rewritten copy of its body before the semantics sees it.

## Instance meaning

Each instance resolves a module definition from the compilation-unit library.
Its parameter overrides are evaluated in the parent elaboration environment,
then the child is instantiated at that point with its declared defaults for
parameters that were not overridden. The override list is source-shaped and
retains the distinction between a literal override and an expression that
must be evaluated in the parent scope. A failed, unknown, or out-of-range
derived dimension is a named `parameter-range` refusal before child state is
allocated.

An instance contributes a child state component, its processes, its memories,
and its port declarations to the composed design. The composed state is a
finite product indexed by hierarchical instance paths. A child declaration
named `q` in `g_lane[1].u_lane` therefore has an identity distinct from `q` in
`g_lane[0].u_lane`. Hierarchical names remain data used by lookup and
diagnostics. Generate-for and generate-if nodes retain their parametric
structure while the resolved instance set is materialized at the selected
parameter point.

## Port connections

Port connections are source-shaped connection nodes. A parent-to-child input
connection is a continuous driver of the child's input window. A child output
connection is a continuous driver of the parent actual window. `inout` uses
the language's net resolution relation in both directions. Connections are
evaluated and settled in the active region with the same four-state semantics
as other continuous assignments. A concatenated, indexed, or part-select
actual keeps its parser-native l-value windows and does not become an
assignment to a temporary signal.

The composed step advances the active and NBA regions for the connected
instances according to the same scheduling relation as a flat design. A child
edge process queues an update in the child's NBA region. The connection layer
settles the resulting output before a dependent parent process is considered.
If the source permits multiple legal process orders, the relational semantics
quantifies over them. The executor may expose its synchronous status, but it
cannot claim schedule independence without the corresponding theorem.

Unknown and high-impedance values on either side of a connection stay
four-state values. An unknown driver is not silently selected as zero. A net
with multiple drivers uses the declared resolution semantics. An unsupported
net type, interface port, or unresolved connection refuses with the construct
and IEEE clause that is outside the route.

## Reusing child theorems

A child theorem is stated over the child's parameter point, child state, port
rows, and observable outputs. The parent proof instantiates that theorem at
the evaluated override point and supplies the connection invariant that maps
parent actual windows to child formal windows. The parent theorem then reasons
about the product state and the connection relation. This is a compositional
reuse of the child theorem and does not require a theorem about a generated
or flattened source program.

## Rows

The differential suite should include Icarus Verilog 13.0 and Xcelium
24.03-s004 rows for the following source-shaped cases.

* A plain child instance with scalar input and output ports.
* A child parameter override using a parent parameter expression and a child
  localparam derived dimension at two parameter points.
* Two child instances with distinct hierarchical names and independent state.
* A generate-for family of child instances with a genvar-indexed input and
  output slice.
* A generate-if selecting one child branch, including the false branch.
* Input, output, and `inout` connections with scalar, concatenated, indexed,
  and part-select actuals.
* A child with a clocked NBA update followed by a parent combinational read.
* Four-state input, output, and inout rows containing x and z, including the
  first cycle and an un-driven output.
* A multi-driver net whose resolution agrees in both simulators and a
  connection shape the route refuses with a named clause.
* A nested child instance and a child parameter that is valid but never used
  in a materializing dimension.

Every row records both simulator versions and separates value agreement from
an expected refusal. No simulator result is inferred from the ordinary route.

## Conservativity

For every instance-free design already admitted by the canonical E memory
route, hierarchical elaboration reduces to the existing `CoreMemDesign`
state, process list, step, and observable view. The conservativity theorem
states equality of the old and composed steps under the empty instance path
and the existing no-child port invariant. It also states that a child whose
ports and processes are outside the new connection fragment remains a named
refusal. The theorem does not assert an answer for unresolved net resolution,
unsupported interface constructs, or a schedule whose legal outcomes have not
been related by the relational semantics.
