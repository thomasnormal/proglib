module tb;
  logic [3:0] a;
  logic en;
  wire [3:0] direct [1:3], nested [1:3], valid [1:3], invalid [1:3];
  wire [3:0] fixed_leaf [1:3], fixed_alias [1:3], varying [1:3], varying_alias [1:3];
  for (genvar n = 1; n <= 3; n++) begin : points
    probe #(.N(n)) plain(a, en, direct[n]);
    agg36 #(.N(n)) header(a, en, nested[n]);
    pkgcase0 #(.N(n)) in_range(a, en, valid[n]);
    pkgcase12 #(.N(n)) out_of_range(a, en, invalid[n]);
    anon20 #(.N(n)) fixed_direct(a, en, fixed_leaf[n]);
    anon28 #(.N(n)) fixed_indirect(a, en, fixed_alias[n]);
    anon23 #(.N(n)) both_direct(a, en, varying[n]);
    anon31 #(.N(n)) both_indirect(a, en, varying_alias[n]);
  end
  task automatic row(input logic [3:0] data, input logic enabled);
    {a,en}={data,enabled}; #1;
    $display("ROW %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b",
             a,en,direct[1],direct[2],direct[3],nested[1],nested[2],nested[3],
             valid[1],valid[2],valid[3],invalid[1],invalid[2],invalid[3],
             fixed_leaf[1],fixed_leaf[2],fixed_leaf[3],fixed_alias[1],fixed_alias[2],fixed_alias[3],
             varying[1],varying[2],varying[3],varying_alias[1],varying_alias[2],varying_alias[3]);
  endtask
  initial begin
    row(0,0);
    row(4'ha,1);
    row(4'h5,0);
    row(4'bx0z1,1);
    row(4'bx0z1,1'bx);
    row(4'bx0z1,1'bz);
    $finish;
  end
endmodule
