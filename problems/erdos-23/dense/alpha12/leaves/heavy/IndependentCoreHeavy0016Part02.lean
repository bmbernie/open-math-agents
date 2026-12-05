import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0016

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves016 : List LeafMove := [
  ⟨0x371cf1c8e3, 0x108e118387c5cb818000, 10973, 0x69acb43287510⟩,
]

private theorem ok016 :
    verifySharpSliceList 6 7 0x8400b 26 21 4 [3, 28, 28]
      moves016 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node016 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x8400b, 21⟩ 4 [3, 28, 28] :=
  nodeCovered_of_slice ok016

end IndependentCoreHeavy0016
