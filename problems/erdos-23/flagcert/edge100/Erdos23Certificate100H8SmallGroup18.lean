import DegreePrunedRootReplay

namespace Erdos23Certificate100H8SmallGroup18
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.plain ⟨5, 0x5e, [
    (24823303961661507899520000000000000, ⟨RootedGraphRow.ofLowerCompact (k := 5) (by decide) 0x5e, by decide⟩)
  ]⟩

end Erdos23Certificate100H8SmallGroup18
