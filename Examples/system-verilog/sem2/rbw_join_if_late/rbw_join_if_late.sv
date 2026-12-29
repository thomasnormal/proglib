module rbw_join_if_late(input logic c, input logic [3:0] a, b, output logic [3:0] y); logic [3:0] t; always_comb begin if (c) t = a; y = t; if (!c) t = b; end endmodule
