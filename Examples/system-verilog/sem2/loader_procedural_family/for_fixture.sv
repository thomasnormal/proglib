module for_fixture(input logic [1:0] limit, output logic y);
  initial begin
    for (int i = 0; i < limit; i++) begin
      y = 1'b1;
    end
  end
endmodule
