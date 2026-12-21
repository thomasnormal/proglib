module string_width_param_e #(parameter string MODE = "on") (
    input logic a,
    output logic [(MODE == "on" ? 1 : 2)-1:0] y);
  assign y[0] = a;
  if (MODE != "on") begin : extra
    assign y[1] = 1'b0;
  end
endmodule
