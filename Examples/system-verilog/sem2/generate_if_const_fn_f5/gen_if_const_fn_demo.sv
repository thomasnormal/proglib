// Clean-room reproducer for Family F5 (Wall 13b): constant function call inside
// a generate-if guard (IEEE 1800-2023 §27.5).

package demo_guard_pkg;
  localparam int unsigned MIN_STAGES = 2;
  function automatic bit stages_ok(input int unsigned n);
    return (n >= MIN_STAGES);
  endfunction
endpackage

module gen_if_const_fn_demo #(
  parameter int unsigned STAGES = 2
) (
  input  logic i_clk,
  input  logic i_rst_n,
  input  logic i_d,
  output logic o_q
);
  logic [STAGES-1:0] pipe_q;
  logic [STAGES-1:0] pipe_d;

  if (demo_guard_pkg::stages_ok(STAGES)) begin : g_ok
    assign pipe_d = {pipe_q[STAGES-2:0], i_d};
  end else begin : g_bad
    assign pipe_d = '0;
  end

  always_ff @(posedge i_clk) begin
    if (!i_rst_n) pipe_q <= '0;
    else          pipe_q <= pipe_d;
  end

  assign o_q = pipe_q[STAGES-1];
endmodule
