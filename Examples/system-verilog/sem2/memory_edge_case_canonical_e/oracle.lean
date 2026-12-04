def extractorRefusal : String :=
  "variable 'mem[0]' driven by always_ff procedure cannot be written to by any other process"
def extractorRefusalSecond : String :=
  "variable 'mem[1]' driven by always_ff procedure cannot be written to by any other process"

def main : IO Unit := do
  IO.println s!"EXTRACTOR REFUSAL {extractorRefusal}"
  IO.println s!"EXTRACTOR REFUSAL {extractorRefusalSecond}"
