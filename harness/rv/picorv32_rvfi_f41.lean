import LeanModels.Refine.RvfiPlatform

/-! Regression for the universal-initial-state writeback rule.  `AND x2,x0,x1`
    has the constant result zero even when x1 has never been written.  A
    reported one is therefore rejected, while the correct known zero remains
    accepted. -/

open LeanModels.Rv
open LeanModels.Refine
open LeanModels.Refine.RvfiPorts

namespace PicoRvfiF41

def row : PayloadData :=
  { payload :=
      { order := 459
        insn := 0x00107133
        trap := 0
        halt := 0
        intr := 0
        mode := 3
        ixl := 1
        rs1Addr := 0
        rs2Addr := 1
        rs1Rdata := 0
        rs2Rdata := 0xff0000ff
        rdAddr := 2
        rdWdata := 1
        pcRdata := 0x00049290
        pcWdata := 0x00049294
        memAddr := 0
        memRmask := 0
        memWmask := 0
        memRdata := 0
        memWdata := 0 }
    rs1Known := true
    rs2Known := true
    rdKnown := true
    memRKnown := 0
    memWKnown := 0 }

def state : TraceState :=
  { imageWords := [(row.payload.pcRdata, row.payload.insn)]
    previousPc := some row.payload.pcRdata
    previousOrder := some 458 }

#guard (RvfiBoundary.acceptsStep picorv32RvfiProfile state 459 row).isNone

def correctRow : PayloadData :=
  { row with payload := { row.payload with rdWdata := 0 } }

#guard (RvfiBoundary.acceptsStep picorv32RvfiProfile state 459 correctRow).isSome

end PicoRvfiF41
