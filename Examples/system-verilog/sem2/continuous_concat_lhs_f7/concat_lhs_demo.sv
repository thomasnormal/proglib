// Clean-room reproducer for Family F7 (Wall 24): concatenation LHS in a
// continuous assignment (IEEE 1800-2023 §§10.3.2, 11.4.12).

module concat_lhs_demo (
  input  logic [11:0] i_word,
  output logic [3:0]  o_hi,
  output logic [7:0]  o_lo
);
  assign {o_hi, o_lo} = i_word;
endmodule
