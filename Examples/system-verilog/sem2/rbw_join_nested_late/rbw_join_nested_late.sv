module rbw_join_nested_late(input logic c, d, input logic [3:0] a, output logic [3:0] y); logic [3:0] t; always_comb begin y = t; if (c) begin if (d) t = a; end end endmodule
