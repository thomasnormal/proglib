module output_formal_fixture(
  input logic [3:0] a,
  output logic [3:0] y
);
  logic [3:0] tmp;
  function automatic logic [3:0] increment(
      input logic [3:0] x,
      output logic [3:0] out
  );
    out = x;
    return x + 4'd1;
  endfunction
  always_comb y = increment(a, tmp);
endmodule
