/*
:name: struct_member_default_live
:description: IEEE 1800-2023 Section 7.2 -- a struct member initializer
  applies when the enclosing variable is declared without an initializer.
:tags: 7.2
:type: simulation
*/
module struct_member_default_live;
  typedef struct { integer a = 5; integer b; } pair_t;
  pair_t value;
  initial begin
    $display("A=%0d B=%0d", value.a, value.b);
    $finish;
  end
endmodule
