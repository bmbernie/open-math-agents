import DegreePrunedRootReplay

namespace Erdos23Certificate100H8SmallGroup5
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.plain ⟨4, 0x1, [
    (30536216678510573184000000000000, ⟨RootedGraphRow.ofLowerCompact (k := 4) (by decide) 0x1, by decide⟩)
  ]⟩

end Erdos23Certificate100H8SmallGroup5
