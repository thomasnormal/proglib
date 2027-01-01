module net_inputs(input wire [3:0] p, q, r, output wire [3:0] yp, yq, yr);
  assign yp = p;
  assign yq = q;
  assign yr = r;
endmodule

module m0_net_start(input wire [3:0] a,
                    output wire [3:0] floating, driven, unknown, pulled, zero,
                    output wire [3:0] empty, connected, omitted,
                    output logic [3:0] fixed_value = 4'b10zx);
  wire  [3:0] w;
  wire  [3:0] d;
  logic [3:0] v;
  tri1  [3:0] p;
  bit   [3:0] b;

  assign d = a;
  assign floating = w;
  assign driven = d;
  assign unknown = v;
  assign pulled = p;
  assign zero = b;
  net_inputs u(.p(), .q(a), .yp(empty), .yq(connected), .yr(omitted));
endmodule
