module genvar_end #(parameter int LG = 2, parameter int EN = 1)
    (input logic d, output logic [3:0] q);
  stage #(.LG(LG), .EN(EN)) u(.d(d), .q(q));
endmodule

module stage #(parameter int LG = 2, parameter int EN = 1)
    (input logic d, output logic [3:0] q);
  localparam int k = 4;
  if (EN) begin : active
    for (genvar k = 0; k < 4; k++) begin : lane
      if (k < LG) assign q[k] = d;
      else assign q[k] = ~d;
    end
  end else assign q = {4{d}};
endmodule
