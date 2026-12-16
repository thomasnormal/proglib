module tb;
  logic [4:0] i_a;
  logic [4:0] o_y;
  package_cast_cascade dut(.i_a(i_a), .o_y(o_y));

  task automatic row(input logic [4:0] bits);
    begin
      i_a = bits;
      #1;
      $display("ROW a=%b y=%b", bits, o_y);
    end
  endtask

  initial begin
    row(5'b00000);
    row(5'b00101);
    row(5'bxxxx1);
    row(5'bzzzz1);
    $finish;
  end
endmodule
