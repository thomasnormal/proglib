/*
:name: typename_typedef
:description: IEEE 1800-2023 Section 20.6 -- $typename of a typedef variable
  uses the canonical data-type spelling.
:tags: 20.6
:type: simulation
// Expected transcript includes: T=<logic[3:0]>.
*/
module typename_typedef;
  typedef logic [3:0] nibble_t;
  nibble_t value;
  initial begin
    $display("T=<%s>", $typename(value));
    $finish;
  end
endmodule
