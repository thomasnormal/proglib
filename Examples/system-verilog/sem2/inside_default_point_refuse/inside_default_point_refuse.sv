module inside_default_point_refuse #(
  parameter int W = 4
) (
  input logic [W-1:0] value,
  output logic hit
);
  assign hit = value inside {W'(1), W'(3)};
endmodule
