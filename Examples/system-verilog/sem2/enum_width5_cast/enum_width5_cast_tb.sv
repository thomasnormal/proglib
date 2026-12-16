module tb;
  logic [7:0] i_a;
  logic [31:0] o_y;
  enum_width5_cast dut(.i_a(i_a), .o_y(o_y));

  task automatic row(input logic [7:0] bits);
    begin
      i_a = bits;
      #1;
      $display("ROW a=%b y=%b", bits, o_y);
    end
  endtask

  initial begin
    row(8'b00000101);
    row(8'bxxxx0101);
    row(8'bzzzz0101);
    $finish;
  end
endmodule
