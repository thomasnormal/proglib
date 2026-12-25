// A true read-before-write inside a constant-bound procedural loop.
module rbw_loop(input logic a, output logic y);
  localparam int unsigned COUNT = 2;
  logic t;
  always_comb begin
    for (int unsigned i = 0; i < COUNT; i++) begin
      y = t;
      t = a;
    end
  end
endmodule
