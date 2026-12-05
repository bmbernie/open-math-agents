import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0003

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves003 : List LeafMove := [
]

private theorem ok003 :
    verifySharpSliceList 6 7 0x844b 26 20 4 [3, 28, 44]
      moves003 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node003 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x844b, 20⟩ 4 [3, 28, 44] :=
  nodeCovered_of_slice ok003

private def moves004 : List LeafMove := [
]

private theorem ok004 :
    verifySharpSliceList 6 7 0x844b 26 20 4 [3, 28, 28]
      moves004 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node004 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x844b, 20⟩ 4 [3, 28, 28] :=
  nodeCovered_of_slice ok004

end IndependentCoreHeavy0003
