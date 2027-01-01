module netinit #(parameter int LG=2) (input logic [15:0] d, output logic [15:0] q);
  adjust #(.LG(LG)) u (.d(d),.q(q));
endmodule
module adjust #(parameter int LG=2) (input logic [15:0] d, output logic [15:0] q);
  localparam int B = LG + 1;
  wire [15-B:0] lo = d[15:B] - (16-B)'(1);
  assign q = {lo,d[B-1:0]};
endmodule
