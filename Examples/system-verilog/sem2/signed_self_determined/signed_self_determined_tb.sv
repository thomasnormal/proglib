module tb;
  logic signed [7:0] a, b;
  logic [7:0] u;
  wire signed_lt, unsigned_ge;
  signed_self_determined dut(.a(a), .b(b), .u(u),
                             .signed_lt(signed_lt), .unsigned_ge(unsigned_ge));
  task row;
    begin #1 $display("ROW a=%b b=%b u=%b signed_lt=%b unsigned_ge=%b",
                     a, b, u, signed_lt, unsigned_ge); end
  endtask
  initial begin
    a=8'h80; b=8'h01; u=8'h80; row();
    a=8'h7f; b=8'h80; u=8'h7f; row();
    a=8'hff; b=8'h00; u=8'hff; row();
    a=8'h01; b=8'hff; u=8'h01; row();
    a=8'bx0000000; b=8'h01; u=8'h80; row();
    a=8'h01; b=8'bz0000000; u=8'bz0000000; row();
    a=8'bxxxxxxxx; b=8'bzzzzzzzz; u=8'bxxxxxxxx; row();
    a=8'bzzzzzzzz; b=8'bxxxxxxxx; u=8'bzzzzzzzz; row();
    $finish;
  end
endmodule
