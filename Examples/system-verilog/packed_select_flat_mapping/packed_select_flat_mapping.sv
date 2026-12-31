/*
:name: packed_select_flat_mapping
:description: §11.5.1 — shared flat offsets for packed labels and wide elements
:tags: 7.4.6 11.5.1
:type: simulation
*/
module packed_select_flat_mapping(
  input logic [0:7] asc,
  input logic [7:0] desc,
  input logic [3:10] nonzero,
  input logic [3:0] index,
  input logic [0:1][3:0] mixed,
  output logic [3:0] asc_plus,
  output logic [3:0] asc_minus,
  output logic [3:0] desc_plus,
  output logic [3:0] desc_minus,
  output logic [3:0] mixed_read,
  output logic [3:0] nonzero_plus,
  output logic [3:0] nonzero_minus,
  output logic [7:0] write_result
);
  always_comb begin
    asc_plus = asc[index +: 4];
    asc_minus = asc[index -: 4];
    desc_plus = desc[index +: 4];
    desc_minus = desc[index -: 4];
    mixed_read = mixed[0][index +: 4];
    nonzero_plus = nonzero[index +: 4];
    nonzero_minus = nonzero[index -: 4];
    write_result = desc;
    write_result[index +: 4] = 4'b1010;
  end
endmodule
