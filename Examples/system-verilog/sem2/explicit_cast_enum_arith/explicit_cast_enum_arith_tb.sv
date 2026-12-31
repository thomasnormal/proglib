module tb;
  logic [3:0] i_op;
  logic delta, negative;
  explicit_cast_enum_arith dut (.i_op(i_op), .o_delta(delta), .o_negative(negative));
  task automatic row(input logic [3:0] op);
    begin
      i_op = op; #1;
      $display("ROW op=%h delta=%b negative=%b", op, delta, negative);
    end
  endtask
  initial begin
    row(4'h3);
    row(4'hd);
    row(4'hf);
    $finish;
  end
endmodule
