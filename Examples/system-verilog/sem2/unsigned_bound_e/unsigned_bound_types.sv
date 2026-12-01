module unsigned_bound_types #(
  parameter int unsigned IU = 3,
  parameter bit [31:0] BP = 3,
  parameter logic [31:0] LP = 3,
  parameter longint unsigned LU = 3,
  parameter byte unsigned BU = 3
) (
  output logic [IU:0] y_iu,
  output logic [BP:0] y_bp,
  output logic [LP:0] y_lp,
  output logic [LU:0] y_lu,
  output logic [BU:0] y_bu
);
  logic mem_iu [0:IU];
  logic mem_bp [0:BP];
  logic mem_lp [0:LP];
  logic mem_lu [0:LU];
  logic mem_bu [0:BU];

  assign y_iu = '0;
  assign y_bp = '0;
  assign y_lp = '0;
  assign y_lu = '0;
  assign y_bu = '0;
endmodule
