module always_comb_old_self_read_e(input logic a, output logic y);
  logic t;
  always_comb begin
    y = t;
    t = a;
  end
endmodule
