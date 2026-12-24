// Runtime indexing of a fixed unpacked array followed by a packed member.
module dynamic_unpacked_member_target #(parameter integer OFF = 1) (
  input logic clk,
  input integer index,
  input logic [1:0] source,
  input integer nba_index,
  input logic [1:0] nba_source,
  output logic [1:0] off0,
  output logic [1:0] off1,
  output logic [1:0] gen0,
  output logic [1:0] gen1,
  output logic [1:0] nba0,
  output logic [1:0] nba1
);
  typedef struct packed { logic [3:0] hi; logic [1:0] lo; } T;
  T off_value [0:1];
  T gen_value [0:1];
  T nba_value [0:1];
  always_comb begin
    off_value[0] = '0;
    off_value[1] = '0;
    off_value[index+OFF].lo = source;
  end
  for (genvar g = 0; g < 1; g++) begin : writes
    always_comb begin
      gen_value[0] = '0;
      gen_value[1] = '0;
      gen_value[index+g].lo = source;
    end
  end
  always_ff @(posedge clk) begin
    nba_value[0] <= '0;
    nba_value[1] <= '0;
    nba_value[nba_index+OFF].lo <= nba_source;
  end
  assign off0 = off_value[0].lo;
  assign off1 = off_value[1].lo;
  assign gen0 = gen_value[0].lo;
  assign gen1 = gen_value[1].lo;
  assign nba0 = nba_value[0].lo;
  assign nba1 = nba_value[1].lo;
endmodule
