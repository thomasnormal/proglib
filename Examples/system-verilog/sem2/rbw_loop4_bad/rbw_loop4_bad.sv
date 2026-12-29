// The unsupported loop route must conservatively see a later runtime-index
// write.  y reads t[3] before the i=3 iteration writes it.
module rbw_loop4_bad(input logic [3:0] a, output logic y);
  localparam int unsigned COUNT = 4;
  logic [3:0] t;
  always_comb begin
    for (int unsigned i = 0; i < COUNT; i++) begin
      y = t[3];
      t[i] = a[i];
    end
  end
endmodule
