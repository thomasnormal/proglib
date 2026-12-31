module port_default_child(input logic p = 1'b1, output logic y);
  assign y = p;
endmodule

module port_default_param_child #(parameter bit D = 1'b1)
    (input logic p = D, output logic y);
  assign y = p;
endmodule

module port_default_alternating(output logic [39:0] y);
  port_default_param_child #(.D(1'b0)) e00(.p(), .y(y[0]));
  port_default_param_child #(.D(1'b1)) o01(.y(y[1]));
  port_default_param_child #(.D(1'b0)) e02(.p(), .y(y[2]));
  port_default_param_child #(.D(1'b1)) o03(.y(y[3]));
  port_default_param_child #(.D(1'b0)) e04(.p(), .y(y[4]));
  port_default_param_child #(.D(1'b1)) o05(.y(y[5]));
  port_default_param_child #(.D(1'b0)) e06(.p(), .y(y[6]));
  port_default_param_child #(.D(1'b1)) o07(.y(y[7]));
  port_default_param_child #(.D(1'b0)) e08(.p(), .y(y[8]));
  port_default_param_child #(.D(1'b1)) o09(.y(y[9]));
  port_default_param_child #(.D(1'b0)) e10(.p(), .y(y[10]));
  port_default_param_child #(.D(1'b1)) o11(.y(y[11]));
  port_default_param_child #(.D(1'b0)) e12(.p(), .y(y[12]));
  port_default_param_child #(.D(1'b1)) o13(.y(y[13]));
  port_default_param_child #(.D(1'b0)) e14(.p(), .y(y[14]));
  port_default_param_child #(.D(1'b1)) o15(.y(y[15]));
  port_default_param_child #(.D(1'b0)) e16(.p(), .y(y[16]));
  port_default_param_child #(.D(1'b1)) o17(.y(y[17]));
  port_default_param_child #(.D(1'b0)) e18(.p(), .y(y[18]));
  port_default_param_child #(.D(1'b1)) o19(.y(y[19]));
  port_default_param_child #(.D(1'b0)) e20(.p(), .y(y[20]));
  port_default_param_child #(.D(1'b1)) o21(.y(y[21]));
  port_default_param_child #(.D(1'b0)) e22(.p(), .y(y[22]));
  port_default_param_child #(.D(1'b1)) o23(.y(y[23]));
  port_default_param_child #(.D(1'b0)) e24(.p(), .y(y[24]));
  port_default_param_child #(.D(1'b1)) o25(.y(y[25]));
  port_default_param_child #(.D(1'b0)) e26(.p(), .y(y[26]));
  port_default_param_child #(.D(1'b1)) o27(.y(y[27]));
  port_default_param_child #(.D(1'b0)) e28(.p(), .y(y[28]));
  port_default_param_child #(.D(1'b1)) o29(.y(y[29]));
  port_default_param_child #(.D(1'b0)) e30(.p(), .y(y[30]));
  port_default_param_child #(.D(1'b1)) o31(.y(y[31]));
  port_default_param_child #(.D(1'b0)) e32(.p(), .y(y[32]));
  port_default_param_child #(.D(1'b1)) o33(.y(y[33]));
  port_default_param_child #(.D(1'b0)) e34(.p(), .y(y[34]));
  port_default_param_child #(.D(1'b1)) o35(.y(y[35]));
  port_default_param_child #(.D(1'b0)) e36(.p(), .y(y[36]));
  port_default_param_child #(.D(1'b1)) o37(.y(y[37]));
  port_default_param_child #(.D(1'b0)) e38(.p(), .y(y[38]));
  port_default_param_child #(.D(1'b1)) o39(.y(y[39]));
endmodule

module port_default_fixture(output logic y_omitted, output logic y_empty,
                            output logic y_param, output logic y_param_empty,
                            output logic [39:0] y, output logic [39:0] y_alternating);
  port_default_child omitted(.y(y_omitted));
  port_default_child explicit_empty(.p(), .y(y_empty));
  port_default_param_child #(.D(1'b0)) parameterized(.y(y_param));
  port_default_param_child #(.D(1'b0)) parameterized_empty(.p(), .y(y_param_empty));
  port_default_alternating alternating(.y(y));
  assign y_alternating = y;
endmodule
