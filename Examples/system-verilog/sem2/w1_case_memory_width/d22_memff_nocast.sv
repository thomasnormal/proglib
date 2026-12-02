module d22_memff_nocast (input logic clk, input logic [7:0] a, input logic [3:0] i, output logic [1:0] z);
  logic [3:0] mem [0:3];
  always_ff @(posedge clk) begin
    mem[i[1:0]] <= ~a[3:0];
    case (mem[i[1:0]])
      8'h4A:   z <= 2'd1;
      8'h0A:   z <= 2'd2;
      default: z <= 2'd3;
    endcase
  end
endmodule
