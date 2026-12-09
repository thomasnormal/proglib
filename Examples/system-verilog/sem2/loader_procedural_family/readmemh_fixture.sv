module readmemh_fixture(output logic [7:0] y);
  logic [7:0] mem [0:0];
  initial begin
    $readmemh("image.hex", mem);
    y = mem[0];
  end
endmodule
