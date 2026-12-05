module nonint_localparam_battery #(parameter int N = 4)
    (input logic [N-1:0] a, output logic [N-1:0] y);
  localparam logic [N-1:0] MASK = 'd1;
  localparam logic unsigned [3:0] U = 4'd2;
  localparam bit [N-1:0] BMASK = 'd4;
  assign y = a ^ MASK ^ U ^ BMASK;
endmodule
