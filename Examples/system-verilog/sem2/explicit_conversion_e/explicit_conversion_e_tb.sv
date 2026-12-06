module explicit_conversion_e_tb;
  logic [7:0] a;
  logic [7:0] y;
  explicit_conversion_e dut(.a(a), .y(y));
  task automatic row(input logic [7:0] av);
    begin
      a = av;
      #1;
      $display("ROW a=%b y=%b", a, y);
    end
  endtask
  initial begin
    row(8'h00);
    row(8'h01);
    row(8'hf8);
    row(8'hxx);
    $finish;
  end
endmodule
