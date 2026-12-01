// Clean-room reproducer for Family F9 (Wall 25).
// 9b: unpacked memory declared inside generate-if (Wall 25: ArraySel / scalar select target)
module gen_if_mem_demo #(
  parameter bit SYNC = 1'b0
) (
  input  logic       i_clk,
  input  logic       i_we,
  input  logic [1:0] i_waddr,
  input  logic [7:0] i_wdata,
  input  logic [1:0] i_raddr,
  output logic [7:0] o_rdata
);
  if (SYNC) begin : g_sync
    logic [7:0] mem_q [4];
    logic [7:0] rd_q;
    always_ff @(posedge i_clk) begin
      if (i_we) mem_q[i_waddr] <= i_wdata;
      rd_q <= mem_q[i_raddr];
    end
    assign o_rdata = rd_q;
  end else begin : g_comb
    logic       bypass;
    logic [7:0] mem_q [4];
    assign bypass  = i_we && (i_waddr == i_raddr);
    assign o_rdata = bypass ? i_wdata : mem_q[i_raddr];
    always_ff @(posedge i_clk) begin
      if (i_we) mem_q[i_waddr] <= i_wdata;
    end
  end
endmodule
