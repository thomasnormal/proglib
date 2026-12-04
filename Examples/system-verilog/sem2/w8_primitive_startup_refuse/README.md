# W8 primitive-startup containment

The two source-order twins contain a primitive output that becomes an edge
clock during time-zero settling after `initial en = 1'b1`. IEEE 1800-2023
§§4.4 and 4.5 require the resulting startup Active event to run before later
regions. Canonical E does not model that startup event queue yet, so both
parser-shaped designs refuse with `Event:primitive-startup-edge`.

Icarus Verilog 13.0 and Xcelium 24.03-s004 agree on the observable startup
rows. `q` is `x` before the time-zero NBA and `1` after the first time slot.
