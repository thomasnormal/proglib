module rbw_join_case_late(input logic [1:0] c, input logic [3:0] a, output logic [3:0] y); logic [3:0] t; always_comb begin y = t; case (c) 2'b00: t = a; default: y = a; endcase end endmodule
