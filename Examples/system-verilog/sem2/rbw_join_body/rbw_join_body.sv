module rbw_join_body(input logic c, d, input logic [3:0] a, b, output logic [3:0] y);
  logic [3:0] t;
  always_comb begin
    if (c) t = a;
    y = t;
    if (d) t = b;
  end
endmodule
