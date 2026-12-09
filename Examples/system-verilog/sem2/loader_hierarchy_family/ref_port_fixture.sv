module ref_child(ref logic [3:0] p);
  assign p = 4'd3;
endmodule

module ref_port_fixture(output logic [3:0] y);
  logic [3:0] value;
  ref_child child(.p(value));
  assign y = value;
endmodule
