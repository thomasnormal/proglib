# Connected child ports — scalar net admission

The hierarchy rung admits one source-shaped port connection. A child input or
output formal is admitted when its declaration is a plain `wire`, its
connection has the same width, and the parser's resolved driver records show
the one driver represented by the connection. For an input formal that record
is the port connection into the formal. For an output formal the check is on
the actual net, whose sole driver is the child port connection. The admitted
envelope is the same continuous-assignment shape as writing the flattened
connection by hand.

The net-kind allow-list has one entry, plain `wire`. `tri`, `tri0`, `tri1`,
`wand`, `wor`, `trireg`, `supply`, `uwire`, and every other net kind remain
loud under `PortConnection:net-kind`. The driver check has one refusal,
`PortConnection:driver`, for every additional or undecidable driver. This
covers continuous assignments, gate or UDP outputs, nested instance outputs,
inout connections, and another port connection to the same actual net. If the
parser cannot provide the complete driver set, the connection is refused.

Width mismatches, omitted input-net connections, inout formals, selected or
computed actual expressions, interface and program instances, differing
timescales, invalid arrays, expansion overflow, and frontend-invalid designs
retain their existing boundaries. No second scheduler, net resolver, implicit
pull store, or alias graph is introduced by this admission.

## Specification anchors

IEEE 1800-2023 §23.3.3.3 specifies a connection to a net port. It defines the
port connection as the continuous relationship between the actual and formal.
IEEE 1800-2023 §§10.3 and 23.3.3 describe the driver sources and port-driver
rules. The extractor therefore relies on the parser's resolved driver records
and admits only the one-driver plain-wire case that its existing assignment
node represents. Every other driver count or net kind remains a refusal.

## Positive and refusal rows

The focused hierarchy tests include admitted input and output plain-wire rows,
including a wire actual, plus refusal rows for a continuous second driver, a
gate output, a nested instance output, an inout connection, a second output port
connection to one actual net, an unconnected input net, a width mismatch, and
all net kinds outside the one-entry allow-list.
