module m_fn_loop (
    input  logic [7:0] a,
    input  logic [7:0] b,
    output logic [7:0] q
);
  function automatic logic [7:0] f_iter (input logic [7:0] x, input logic [7:0] y);
    logic [7:0] rem;
    logic [7:0] quo;
    rem = x;
    quo = 8'd0;
    while (rem >= y && y != 8'd0) begin
      rem = rem - y;
      quo = quo + 8'd1;
    end
    return quo;
  endfunction

  assign q = f_iter(a, b);
endmodule
