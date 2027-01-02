module once #(parameter int MODE=1) (input wire a, output wire y);
  localparam int V = MODE == 0 ? (-2147483647 - 1) :
                     MODE == 1 ? -1 : MODE == 2 ? 2147483646 : 2147483647;
  for (genvar i=V; i<V+1; i++) begin : one
    assign y = a;
  end
endmodule
