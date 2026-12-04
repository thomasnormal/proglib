# Interface-member event-control refusal

This clean-room fixture isolates an event control whose signal is a member of
an interface instance. The approved extractor retains the parser-shaped event
as `signal: "bus.clk"`, while the ordinary canonical-E route refuses the
interface instance by name. It does not report an extractor-internal error or
silently drop the event control. The boundary is IEEE 1800-2023 §§9.4.2 and
25.3. Source compilation is accepted by both pinned simulators.
