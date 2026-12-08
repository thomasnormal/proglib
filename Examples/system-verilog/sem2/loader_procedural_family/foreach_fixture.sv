module foreach_fixture(output logic y);
  logic [1:0] a [0:1];
  initial begin
    foreach (a[i]) y = 1'b1;
  end
endmodule
