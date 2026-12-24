module always_comb_case_complete_e (
  input logic [1:0] s,
  input logic [3:0] a,
  input logic [3:0] b,
  input logic [3:0] c,
  output logic [3:0] y
);
  logic [3:0] t;
  always_comb begin
    case (s)
      2'd0: t = a;
      2'd1: t = b;
      default: t = c;
    endcase
    y = t;
    t = a;
  end
endmodule
