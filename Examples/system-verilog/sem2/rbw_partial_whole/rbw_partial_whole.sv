// A partial write followed by a whole read is still a self-read.  Bits 3:1
// of t are read before their later whole-vector write.
module rbw_partial_whole(input logic [3:0] a, output logic [3:0] y);
  logic [3:0] t;
  always_comb begin
    t[0] = a[0];
    y = t;
    t = a;
  end
endmodule
