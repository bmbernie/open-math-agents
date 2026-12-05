import DegreePrunedRootReplay

namespace Erdos23Certificate101To102H8Group0
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 101 102 :=
  EvaluatedRootGroup.plain ⟨5, 0xc, [
    (474753699975139200000000000000, ⟨RootedGraphRow.ofLowerCompact (k := 5) (by decide) 0xc, by decide⟩)
  ]⟩

end Erdos23Certificate101To102H8Group0
