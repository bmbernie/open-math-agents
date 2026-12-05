import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0009

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves019 : List LeafMove := [
]

private theorem ok019 :
    verifySharpSliceList 6 7 0x10004b 26 21 3 [3, 28, 44, 44]
      moves019 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node019 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 3 [3, 28, 44, 44] :=
  nodeCovered_of_slice ok019

private def moves020 : List LeafMove := [
]

private theorem ok020 :
    verifySharpSliceList 6 7 0x10004b 26 21 3 [3, 28, 44, 28]
      moves020 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node020 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 3 [3, 28, 44, 28] :=
  nodeCovered_of_slice ok020

private def moves022 : List LeafMove := [
]

private theorem ok022 :
    verifySharpSliceList 6 7 0x10004b 26 21 3 [3, 28, 28, 60]
      moves022 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node022 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 3 [3, 28, 28, 60] :=
  nodeCovered_of_slice ok022

end IndependentCoreHeavy0009
