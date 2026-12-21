module w14_narrow_mem_e #(
    parameter int unsigned P_W = 8,
    parameter int unsigned P_D = 4
) (
    input  logic                    clk,
    input  logic                    we,
    input  logic [$clog2(P_D)-1:0]  addr,
    input  logic [P_W-1:0]          wdata,
    output logic [P_W-1:0]          rdata
);
  logic [P_W-1:0] mem_q [0:P_D-1];
  always_ff @(posedge clk) begin
    if (we) mem_q[addr] <= wdata;
  end
  assign rdata = mem_q[addr];
endmodule
