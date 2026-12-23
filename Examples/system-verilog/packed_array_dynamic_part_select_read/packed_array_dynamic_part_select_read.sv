/*
:name: packed_array_dynamic_part_select_read
:description: §11.5.1 — run-time indexed reads on an ascending packed vector
:tags: 11.5.1
:type: simulation
*/
module top(
  input logic [0:7] value,
  input logic [4:0] index,
  output logic [3:0] plus_read,
  output logic [3:0] minus_read
);
  assign plus_read = value[index +: 4];
  assign minus_read = value[index -: 4];
endmodule
