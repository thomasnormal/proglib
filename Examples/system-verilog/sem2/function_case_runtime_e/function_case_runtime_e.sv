module function_case_runtime_e (
  input logic [3:0] a,
  output logic [3:0] y
);
  function automatic logic [3:0] map4(input logic [3:0] x);
    logic [3:0] t;
    case (x)
      4'h0: t = 4'ha;
      4'h1: t = 4'h5;
      4'hf: t = 4'h3;
      default: t = 4'hc;
    endcase
    return t;
  endfunction
  assign y = map4(a);
endmodule
