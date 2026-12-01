// Out-of-range constant labels in procedural blocking writes (always_comb): one-dimensional
// and element width 3, below and past the range; the writes have no effect (11.5.1).
module pea_oor_comb (input logic [3:0] a, output logic [7:0] v, output logic [1:0][2:0] r);
  always_comb begin
    v = {a, a};
    v[-1] = 1'b1;
    v[8] = 1'b1;
    v[0] = ~a[0];
  end
  always_comb begin
    r = {a[2:0], a[2:0]};
    r[-1] = 3'b111;
    r[2] = 3'b111;
    r[1] = ~a[2:0];
  end
endmodule
