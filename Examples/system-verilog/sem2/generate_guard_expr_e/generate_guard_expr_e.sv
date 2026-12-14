module generate_guard_expr_e #(parameter integer WIDTH = 2)(input logic a, output logic y);
  if ((WIDTH + 1) > 2) begin : yes
    assign y = a;
  end else begin : no
    assign y = 1'b0;
  end
endmodule
