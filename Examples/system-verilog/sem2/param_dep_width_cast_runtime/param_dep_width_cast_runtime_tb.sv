module tb;
  logic [2:0] i_idx;
  logic [1:0] i_off;
  wire [4:0] o_addr;

  param_dep_width_cast_runtime #(.N(8), .K(4)) dut(
    .i_idx(i_idx), .i_off(i_off), .o_addr(o_addr));

  initial begin
    i_idx = 3'b000; i_off = 2'b00;
    #1 $display("ROW %b %b %b", i_idx, i_off, o_addr);
    i_idx = 3'b001; i_off = 2'b10;
    #1 $display("ROW %b %b %b", i_idx, i_off, o_addr);
    i_idx = 3'b011; i_off = 2'b01;
    #1 $display("ROW %b %b %b", i_idx, i_off, o_addr);
    i_idx = 3'bx01; i_off = 2'b1z;
    #1 $display("ROW %b %b %b", i_idx, i_off, o_addr);
    $finish;
  end
endmodule
