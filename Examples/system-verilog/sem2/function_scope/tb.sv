module tb;
  logic a, b;
  wire y, p, bypass, q;
  localparam logic [3:0] values = 4'bzx10;
  function_scope #(.USE_CHILD(1)) active(a, b, y, p);
  function_scope #(.USE_CHILD(0)) inactive(a, b, bypass, q);
  initial begin
    for (int i = 0; i < 16; ++i) begin
      a = values[i / 4];
      b = values[i % 4];
      #1;
      $display("ROW %b %b %b %b %b %b", a, b, y, p, bypass, q);
    end
    $finish;
  end
endmodule
