/-! The 0-parameter nested-generate wall is a deliberate canonical-E
resource refusal: forcing the generated design value exceeds the fixed
`PDesign.surfaceFuel [] = 68` budget. The checker invokes the approved loader
in a bounded subprocess and records `REPRO_E_TIMEOUT`; this file stays
non-evaluating so the repository build cannot hang. -/

def refusal : String := "REPRO_E_TIMEOUT"

#guard refusal == "REPRO_E_TIMEOUT"
