// A runtime-index write can change a remembered branch condition.  The
// second t[0] test must not reuse the first choice after t[i] is written.
module rbw_dyn_condition_flip(input logic [3:0] a, b, input logic [1:0] i, output logic [3:0] y);
  logic [3:0] t, q;
  always_comb begin
    t = a;
    if (t[0]) y = 0;
    else q = b;
    t[i] = b[i];
    if (t[0]) y = 0;
    else begin y = q; q = a; end
  end
endmodule
