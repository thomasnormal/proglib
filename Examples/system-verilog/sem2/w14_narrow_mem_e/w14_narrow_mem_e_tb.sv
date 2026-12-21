module w14_narrow_mem_e_tb;
  logic       clk = 0, we;
  logic [1:0] addr;
  logic [0:0] wd1, rd1;
  logic [2:0] wd3, rd3;
  w14_narrow_mem_e #(.P_W(1), .P_D(4)) dut1 (.clk(clk), .we(we), .addr(addr), .wdata(wd1), .rdata(rd1));
  w14_narrow_mem_e #(.P_W(3), .P_D(4)) dut3 (.clk(clk), .we(we), .addr(addr), .wdata(wd3), .rdata(rd3));
  task automatic step(input logic iwe, input logic [1:0] ia, input logic i1, input logic [2:0] i3);
    begin
      we = iwe; addr = ia; wd1 = i1; wd3 = i3;
      #5 clk = 1; #5 clk = 0;
      $display("%0b %0d %0b %0d %0b %0d", we, addr, wd1, wd3, rd1, rd3);
    end
  endtask
  initial begin
    $display("we addr wd1 wd3 rd1 rd3");
    step(1'b1, 2'd0, 1'b1, 3'd5);
    if (rd1 !== 1'b1 || rd3 !== 3'd5) $fatal(1, "w14 row0");
    step(1'b1, 2'd2, 1'b0, 3'd3);
    if (rd1 !== 1'b0 || rd3 !== 3'd3) $fatal(1, "w14 row1");
    step(1'b0, 2'd0, 1'b0, 3'd0);
    if (rd1 !== 1'b1 || rd3 !== 3'd5) $fatal(1, "w14 row2");
    step(1'b0, 2'd2, 1'b1, 3'd7);
    if (rd1 !== 1'b0 || rd3 !== 3'd3) $fatal(1, "w14 row3");
    $display("PASS w14_narrow_mem_e");
    $finish;
  end
endmodule
