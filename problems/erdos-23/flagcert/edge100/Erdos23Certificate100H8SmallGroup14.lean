import DegreePrunedRootReplay

namespace Erdos23Certificate100H8SmallGroup14
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.plain ⟨5, 0xb, [
    (17003358625906735125120000000000000, ⟨RootedGraphRow.ofUpperCompact (k := 5) (by decide) 0xb, by decide⟩)
  ]⟩

end Erdos23Certificate100H8SmallGroup14
