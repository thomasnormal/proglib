module memory_operand_cast_e #(parameter integer W = 8, parameter integer P = 4)(
  input logic [1:0] i,
  output logic [7:0] u8,
  output logic [3:0] u4,
  output logic [15:0] u16,
  output logic [7:0] s8,
  output logic [15:0] s16
);
  logic [W-1:0] um [0:P-1];
  logic signed [W-1:0] sm [0:P-1];
  initial begin
    um[0] = 8'h12;
    um[1] = 8'hf0;
    um[2] = 8'hx5;
    um[3] = 8'hz3;
    sm[0] = -8'sd2;
    sm[1] = -8'sd8;
    sm[2] = 8'sh7f;
    sm[3] = -8'sd128;
  end
  assign u8 = 8'(um[i]);
  assign u4 = 4'(um[i]);
  assign u16 = 16'(um[i]);
  assign s8 = 8'(sm[i]);
  assign s16 = 16'(sm[i]);
endmodule
