import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0009

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves023 : List LeafMove := [
]

private theorem ok023 :
    verifySharpSliceList 6 7 0x10004b 26 21 3 [3, 28, 28, 44]
      moves023 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node023 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 3 [3, 28, 28, 44] :=
  nodeCovered_of_slice ok023

private def moves024 : List LeafMove := [
]

private theorem ok024 :
    verifySharpSliceList 6 7 0x10004b 26 21 3 [3, 28, 28, 28]
      moves024 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node024 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 3 [3, 28, 28, 28] :=
  nodeCovered_of_slice ok024

end IndependentCoreHeavy0009
