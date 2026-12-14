package constant_select_types;
  localparam bit [3:0] IMPLEMENTED = 4'b1010;
endpackage

module constant_function_selects_e #(parameter int unsigned DEPTH = 3) (
    output logic [3:0] y
);
  localparam int unsigned PTR_W = (DEPTH > 1) ? $clog2(DEPTH) : 1;

  function automatic logic [3:0] words(input logic [15:0] bits);
    logic [3:0] w;
    int i;
    begin
      w = '0;
      for (i = 0; i < 4; i++) begin
        w[i] = (bits[4*i +: 4] != '0);
      end
      return w;
    end
  endfunction

  function automatic logic [7:0] cap(input int unsigned row);
    if (!constant_select_types::IMPLEMENTED[row]) return 8'd0;
    return 8'd7;
  endfunction

  localparam logic [3:0] WORDS = words(16'h0010);
  localparam logic [PTR_W-1:0] LAST = PTR_W'(DEPTH - 1);
  localparam logic [7:0] CAP = cap(1);
  assign y = WORDS | LAST | CAP[3:0];
endmodule
