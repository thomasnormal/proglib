// A constant-bound loop writes each bit before the whole-vector read.
module rbw_loop_ok(input logic [3:0] a, output logic [3:0] y);
  logic [3:0] t;
  always_comb begin
    for (int unsigned i = 0; i < 4; i++) begin
      t[i] = a[i];
    end
    y = t;
  end
endmodule
