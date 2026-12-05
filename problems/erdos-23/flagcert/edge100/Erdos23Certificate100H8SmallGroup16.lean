import DegreePrunedRootReplay

namespace Erdos23Certificate100H8SmallGroup16
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.plain ⟨5, 0x4b, [
    (4256801420330770930080000000000000, ⟨RootedGraphRow.ofUpperCompact (k := 5) (by decide) 0x4b, by decide⟩)
  ]⟩

end Erdos23Certificate100H8SmallGroup16
