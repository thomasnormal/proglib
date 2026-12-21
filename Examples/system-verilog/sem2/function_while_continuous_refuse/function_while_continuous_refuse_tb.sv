module tb_w09;
  logic [7:0] a, b, q;
  m_fn_loop dut (.a(a), .b(b), .q(q));
  task automatic check(input logic [7:0] xa, input logic [7:0] xb);
    begin
      a = xa; b = xb; #1;
      $display("ROW %b %b %b", a, b, q);
    end
  endtask
  initial begin
    check(8'd0,   8'd5);
    check(8'd19,  8'd5);
    check(8'd20,  8'd5);
    check(8'd19,  8'd0);
    check(8'd255, 8'd16);
    check(8'bx0000001, 8'd5);
    check(8'd19, 8'bz0000101);
    check(8'bxxxxxxxx, 8'bz0000101);
    $finish;
  end
endmodule
