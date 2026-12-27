import LeanModels

namespace Examples.python.dictcomp_lab.proof

open LeanModels LeanModels.Python

load_program dictcomp_lab from "Examples/python/dictcomp_lab/dictcomp_lab.json"

set_option maxHeartbeats 1600000 in
theorem from_range_total : dictcomp_lab.from_range(2, 7) ==>
    ((2, -1) : PyInt × PyInt) := by
  exact CallsTo.intro 16 (by rfl)

end Examples.python.dictcomp_lab.proof
