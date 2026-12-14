package generate_bound_parameter_types;
  parameter int unsigned w0 = 8;
  typedef logic [w0-1:0] word_t;
endpackage

module generate_bound_parameter_source #(parameter int unsigned q = 2,
                                         parameter int unsigned r = 1,
                                         parameter int unsigned c = 1)
  (input logic clk,
   input logic [q*(r+1)+c-1:0] d);
endmodule

module generate_bound_parameter_checker #(parameter int unsigned q = 2,
                                          parameter int unsigned r = 1,
                                          parameter int unsigned c = 1)
  (input logic clk,
   input logic [q*(r+1)+c-1:0] d);
  localparam int unsigned s = r + 1;
  localparam int unsigned n = q * s + c;
  logic [n-1:0] hot;
  generate_bound_parameter_types::word_t rec [n:0];
  generate_bound_parameter_types::word_t src [n-1:0];
  for (genvar i = 0; i < n; i++) begin : g
    assign rec[i+1] = hot[i] ? src[i] : '0;
    a: assert property (@(posedge clk) hot[i] |-> (rec[i+1] == src[i]));
  end
endmodule

bind generate_bound_parameter_source generate_bound_parameter_checker
  #(.q(q), .r(r), .c(c)) u (.*);
