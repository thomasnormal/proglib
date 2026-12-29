module rbw_join_else_late(input logic c, input logic [3:0] a, output logic [3:0] y); logic [3:0] t; always_comb begin y = t; if (c) y = a; else t = a; end endmodule
