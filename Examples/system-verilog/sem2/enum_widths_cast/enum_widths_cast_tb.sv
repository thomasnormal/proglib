module tb;
  logic [7:0] i_a;
  logic [7:0] o2, o3, o4, o5, o6, o7, o8;
  enum_widths_cast dut(.i_a(i_a), .o2(o2), .o3(o3), .o4(o4), .o5(o5), .o6(o6), .o7(o7), .o8(o8));
  initial begin
    i_a = 8'h00; #1; $display("ROW i=00000000 o2=%b o3=%b o4=%b o5=%b o6=%b o7=%b o8=%b", o2, o3, o4, o5, o6, o7, o8);
    i_a = 8'h05; #1; $display("ROW i=00000101 o2=%b o3=%b o4=%b o5=%b o6=%b o7=%b o8=%b", o2, o3, o4, o5, o6, o7, o8);
    i_a = 8'hx5; #1; $display("ROW i=xxxx0101 o2=%b o3=%b o4=%b o5=%b o6=%b o7=%b o8=%b", o2, o3, o4, o5, o6, o7, o8);
    i_a = 8'hzz; #1; $display("ROW i=zzzzzzzz o2=%b o3=%b o4=%b o5=%b o6=%b o7=%b o8=%b", o2, o3, o4, o5, o6, o7, o8);
    $finish;
  end
endmodule
