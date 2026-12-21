module tb_w15;
  logic       clk = 0, we;
  logic [1:0] addr;
  logic [7:0] wdata, rdata;
  logic       we_q;
  m_parent_mem #(.P_W(8), .P_D(4)) dut (
      .i_clk(clk), .i_we(we), .i_addr(addr),
      .i_wdata(wdata), .o_rdata(rdata), .o_we_q(we_q)
  );
  task automatic step(input logic iwe, input logic [1:0] ia, input logic [7:0] iw);
    begin
      we = iwe; addr = ia; wdata = iw;
      #5 clk = 1; #5 clk = 0;
      $display("%0b %0d %02h %02h %0b", we, addr, wdata, rdata, we_q);
    end
  endtask
  initial begin
    $display("we addr wdata rdata we_q");
    step(1'b1, 2'd0, 8'h11);
    if (rdata !== 8'h11 || we_q !== 1'b1) $fatal(1, "w15 row0");
    step(1'b1, 2'd2, 8'hA5);
    if (rdata !== 8'hA5 || we_q !== 1'b1) $fatal(1, "w15 row1");
    step(1'b0, 2'd0, 8'hFF);
    if (rdata !== 8'h11 || we_q !== 1'b0) $fatal(1, "w15 row2");
    step(1'b0, 2'd2, 8'h00);
    if (rdata !== 8'hA5 || we_q !== 1'b0) $fatal(1, "w15 row3");
    $display("PASS w15");
    $finish;
  end
endmodule
