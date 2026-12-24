module dynamic_unpacked_target_e (
  input  logic [7:0] value,
  input  logic [1:0] index,
  output logic [7:0] observed
);
  logic [7:0] cells [0:3];

  always_comb begin
    cells[0] = 8'h10;
    cells[1] = 8'h20;
    cells[2] = 8'h30;
    cells[3] = 8'h40;
    cells[index] = value;
    observed = cells[1] ^ cells[3];
  end
endmodule
