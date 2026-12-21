module m_leaf_ff (
    input  logic i_clk,
    input  logic i_d,
    output logic o_q
);
  always_ff @(posedge i_clk) o_q <= i_d;
endmodule

module m_parent_mem #(
    parameter int unsigned P_W = 8,
    parameter int unsigned P_D = 4
) (
    input  logic                   i_clk,
    input  logic                   i_we,
    input  logic [$clog2(P_D)-1:0] i_addr,
    input  logic [P_W-1:0]         i_wdata,
    output logic [P_W-1:0]         o_rdata,
    output logic                   o_we_q
);
  logic [P_W-1:0] mem_q [0:P_D-1];
  always_ff @(posedge i_clk) if (i_we) mem_q[i_addr] <= i_wdata;
  assign o_rdata = mem_q[i_addr];
  m_leaf_ff u_leaf (.i_clk(i_clk), .i_d(i_we), .o_q(o_we_q));
endmodule
