// A constant out-of-range write selects no bit and must not invalidate a
// remembered condition or create a self-read refusal.
module rbw_oob_condition_ok(input logic [3:0] a, b, output logic [3:0] y);
  logic [3:0] t, q;
  always_comb begin
    t = a;
    if (t[0]) y = 0;
    else q = b;
    t[-1] = b[0];
    if (t[0]) y = 0;
    else begin y = q; q = a; end
  end
endmodule
