module net_slices_generate_e_tb;
  logic [11:0] x; wire [11:0] y;
  net_slices_generate_e dut(.x(x), .y(y));
  initial begin
    x=12'h123; #1 $display("ROW y=%h",y);
    x=12'habc; #1 $display("ROW y=%h",y);
    x=12'hff0; #1 $display("ROW y=%h",y);
    $finish;
  end
endmodule
