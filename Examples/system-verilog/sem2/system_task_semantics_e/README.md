# System-task statements in procedural blocks

IEEE 1800-2023 §§20.10 and 21.2 define $display, $write, $info,
$warning, and $error as diagnostic tasks. With admitted argument
expressions, they have no effect on design state. IEEE 1800-2023 §20.11 defines
$fatal, $finish, and $stop as simulation-termination tasks. A reached
termination task produces a named termination result in the canonical E route, including when its admitted arguments are evaluated in a clocked process.

The extractor retains these source-shaped tasks as SysCall statement nodes.
The canonical E classifies every retained task through one total classifier.
Severity tasks execute as state-preserving statements. Termination tasks are
admitted structurally but return SimulationTerminated:<kind>: <text> when
reached. Other unsupported statement kinds remain loud. Side-effecting
severity arguments remain refused by the extractor.

Simulator rows use Icarus Verilog 13.0
(s20250103-64-gdad78d525) and Xcelium 24.03-s004.

- display_cond.sv: under if (fire), %m fire=%0d prints tb.dut fire=1
  and the state rows are q=1 at t=1 and q=0 at t=3.
- display_event.sv: an event-controlled process prints event-display when
  fire is set and then produces q=1. Both simulators agree on those rows.
- fatal_not_reached.sv: fire=1 keeps $fatal unreachable and the source
  reaches $finish at t=5, with q=1 at t=1.
- fatal_reached.sv: fire=1 reaches $fatal at t=1. Both simulators
  terminate there and report simulation-only termination.

- fatal_after.sv: the reached `$fatal(1, "stop %0d", fire)` terminates before the following `$display("AFTER")` or assignment. Both simulators agree that `AFTER` is absent.
