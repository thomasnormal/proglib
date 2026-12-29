// IEEE 1800-2023 §6.6.6 supply nets have permanent constant drivers.
module supply_net_fixture(input logic a, output logic y);
  supply1 one;
  supply0 zero;
  assign y = (a & one) | zero;
endmodule
