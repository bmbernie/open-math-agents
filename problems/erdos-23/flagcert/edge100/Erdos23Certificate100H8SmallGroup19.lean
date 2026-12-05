import DegreePrunedRootReplay

namespace Erdos23Certificate100H8SmallGroup19
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.plain ⟨5, 0xde, [
    (29210025830935464123840000000000000, ⟨RootedGraphRow.ofUpperCompact (k := 5) (by decide) 0xde, by decide⟩)
  ]⟩

end Erdos23Certificate100H8SmallGroup19
