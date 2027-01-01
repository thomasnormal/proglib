module signed_mul_context_e_tb;
  logic clk, a;
  logic [7:0] w, x;
  wire signed [16:0] p;
  wire q;
  signed_mul_context_e dut(.*);
  task row(input [8*7-1:0] label, input [7:0] ww, input [7:0] xx);
    begin w=ww; x=xx; #1; $display("ROW %0s p=%b q=%b", label, p, q); end
  endtask
  initial begin
    clk=0; a=0;
    row("64x4", 8'd64, 8'd4);
    row("64x8", 8'd64, 8'd8);
    row("neg64x9", -8'sd64, 8'd9);
    row("3x5", 8'd3, 8'd5);
    row("x4", 8'bx, 8'd4);
    row("z4", 8'bz, 8'd4);
    row("64xz", 8'd64, 8'bx);
    row("64zz", 8'd64, 8'bz);
    $finish;
  end
endmodule
