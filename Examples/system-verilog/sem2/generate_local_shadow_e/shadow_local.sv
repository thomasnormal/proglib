module shadow_local #(parameter int LG = 2, parameter int EN = 1)
    (input logic d, output logic [3:0] q);
  stage #(.LG(LG), .EN(EN)) u(.d(d), .q(q));
endmodule

module stage #(parameter int LG = 2, parameter int EN = 1)
    (input logic d, output logic [3:0] q);
  localparam int NI = 0;
  localparam int G = 1;
  if (EN) begin : active
    for (genvar s = 0; s < 2; s++) begin : step
      localparam int NI = LG - 1 - s;
      localparam int G = NI + 1;
      for (genvar k = 0; k < 2; k++) begin : lane
        if (k < NI) assign q[2*s+k] = d;
        else if (k < G) assign q[2*s+k] = ~d;
        else assign q[2*s+k] = 1'b0;
      end
    end
  end else assign q = {4{d}};
endmodule
