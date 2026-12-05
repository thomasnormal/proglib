// Unsized x/z fill literals in a parametric family. Canonical E retains
// the source-shaped case and continuous assignment and evaluates each width.
module ux_pdep_fill #(parameter int N = 8) (
  input  logic clk,
  input  logic [1:0] s,
  output logic [N-1:0] y1,
  output logic [N-1:0] y2
);
  assign y2 = 'bz;
  always_comb begin
    case (s)
      2'd0:    y1 = '0;
      2'd1:    y1 = '1;
      default: y1 = 'bx;
    endcase
  end
endmodule
