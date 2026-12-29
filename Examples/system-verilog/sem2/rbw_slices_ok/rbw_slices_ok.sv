// Every bit is written before the whole-vector read.
module rbw_slices_ok(input logic [3:0] a, output logic [3:0] y);
  logic [3:0] t;
  always_comb begin
    t[0] = a[0];
    t[3:1] = a[3:1];
    y = t;
  end
endmodule
