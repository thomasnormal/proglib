// A default-then-override always_comb process feeds a continuous consumer.
// The canonical E2 route loads this source, while the retained E0 route
// refuses the open IEEE 1800-2023 §4.7 suspension between blocking writes.
module schedule_preemptive_refuse_e (
  input  logic       i_sel,
  input  logic [3:0] i_a,
  input  logic [3:0] i_b,
  output logic [3:0] o_y
);
  logic [3:0] mid;
  always_comb begin
    mid = i_a;
    if (i_sel) mid = i_b;
  end
  assign o_y = mid ^ 4'h5;
endmodule
