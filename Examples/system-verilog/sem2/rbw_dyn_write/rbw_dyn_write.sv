// A runtime-index write does not establish the untouched bits of t.  The
// following whole-vector read is therefore simulator-dependent.
module rbw_dyn_write(input logic [3:0] a, input logic [1:0] s, output logic [3:0] y);
  logic [3:0] t;
  always_comb begin
    t[s] = a[s];
    y = t;
  end
endmodule
