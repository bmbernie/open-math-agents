import DegreePrunedRootReplay

namespace Erdos23Certificate100H8SmallGroup17
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.plain ⟨5, 0x4d, [
    (49078587650826170828160000000000000, ⟨RootedGraphRow.ofLowerCompact (k := 5) (by decide) 0x4d, by decide⟩)
  ]⟩

end Erdos23Certificate100H8SmallGroup17
