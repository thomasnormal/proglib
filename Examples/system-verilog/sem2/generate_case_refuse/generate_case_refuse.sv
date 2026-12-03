module f5_26_gencase #(parameter int N = 1) (input logic [7:0] a, output logic [7:0] y);
  function automatic int sel(input int n);
    case (n)
      0: return 5;
      1: return 7;
      default: return 9;
    endcase
  endfunction
  case (sel(N))
    5: begin : c5
      assign y = a ^ 8'h55;
    end
    7: begin : c7
      assign y = a ^ 8'h77;
    end
    default: begin : cd
      assign y = a;
    end
  endcase
endmodule
