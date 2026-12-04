/- Parser-native receipt for the current Slang boundary on this source. -/
namespace Examples.«system-verilog».sem2.memory_edge_case_canonical_e

def extractorRefusal : String :=
  "variable 'mem[0]' driven by always_ff procedure cannot be written to by any other process"

def extractorRefusalSecond : String :=
  "variable 'mem[1]' driven by always_ff procedure cannot be written to by any other process"

#guard extractorRefusal == "variable 'mem[0]' driven by always_ff procedure cannot be written to by any other process"
#guard extractorRefusalSecond == "variable 'mem[1]' driven by always_ff procedure cannot be written to by any other process"

end Examples.«system-verilog».sem2.memory_edge_case_canonical_e
