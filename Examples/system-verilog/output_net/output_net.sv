module output_net(input wire [3:0] a,
                  output wire [3:0] bare, driven,
                  output [3:0] implicit_wire,
                  output tri floating_tri, output uwire unique_net,
                  output tri0 lo, output tri1 hi,
                  output supply0 gnd, output supply1 vcc,
                  output wand and_net, output wor or_net,
                  output logic [3:0] uninit,
                  output bit [3:0] two,
                  output logic [3:0] fixed_value = 4'b10zx);
  assign driven = a;
endmodule
