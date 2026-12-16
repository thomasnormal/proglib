// Package enum explicit int' casts across every small packed width (IEEE 1800-2023 §§6.19, 6.24.1, 11.2.1).
package enum_widths_pkg;
  typedef enum logic [1:0] { E2_0 = 2'd0, E2_1 = 2'd2 } enum2_t;
  typedef enum logic [2:0] { E3_0 = 3'd0, E3_1 = 3'd4 } enum3_t;
  typedef enum logic [3:0] { E4_0 = 4'd0, E4_1 = 4'd8 } enum4_t;
  typedef enum logic [4:0] { E5_0 = 5'd0, E5_1 = 5'd16 } enum5_t;
  typedef enum logic [5:0] { E6_0 = 6'd0, E6_1 = 6'd32 } enum6_t;
  typedef enum logic [6:0] { E7_0 = 7'd0, E7_1 = 7'd64 } enum7_t;
  typedef enum logic [7:0] { E8_0 = 8'd0, E8_1 = 8'd128 } enum8_t;
endpackage

module enum_widths_cast (
  input logic [7:0] i_a,
  output logic [7:0] o2,
  output logic [7:0] o3,
  output logic [7:0] o4,
  output logic [7:0] o5,
  output logic [7:0] o6,
  output logic [7:0] o7,
  output logic [7:0] o8
);
  localparam int unsigned K2 = int'(enum_widths_pkg::E2_1);
  localparam int unsigned K3 = int'(enum_widths_pkg::E3_1);
  localparam int unsigned K4 = int'(enum_widths_pkg::E4_1);
  localparam int unsigned K5 = int'(enum_widths_pkg::E5_1);
  localparam int unsigned K6 = int'(enum_widths_pkg::E6_1);
  localparam int unsigned K7 = int'(enum_widths_pkg::E7_1);
  localparam int unsigned K8 = int'(enum_widths_pkg::E8_1);
  assign o2 = i_a ^ K2;
  assign o3 = i_a ^ K3;
  assign o4 = i_a ^ K4;
  assign o5 = i_a ^ K5;
  assign o6 = i_a ^ K6;
  assign o7 = i_a ^ K7;
  assign o8 = i_a ^ K8;
endmodule
