import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0009

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves012 : List LeafMove := [
]

private theorem ok012 :
    verifySharpSliceList 6 7 0x10004b 26 21 3 [3, 28, 44, 60]
      moves012 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node012 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 3 [3, 28, 44, 60] :=
  nodeCovered_of_slice ok012

private def moves014 : List LeafMove := [
]

private theorem ok014 :
    verifySharpSliceList 6 7 0x10004b 26 21 2 [3, 28, 44, 52, 60]
      moves014 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node014 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 2 [3, 28, 44, 52, 60] :=
  nodeCovered_of_slice ok014

private def moves015 : List LeafMove := [
]

private theorem ok015 :
    verifySharpSliceList 6 7 0x10004b 26 21 2 [3, 28, 44, 52, 56]
      moves015 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node015 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 2 [3, 28, 44, 52, 56] :=
  nodeCovered_of_slice ok015

private def moves016 : List LeafMove := [
]

private theorem ok016 :
    verifySharpSliceList 6 7 0x10004b 26 21 2 [3, 28, 44, 52, 52]
      moves016 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node016 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 2 [3, 28, 44, 52, 52] :=
  nodeCovered_of_slice ok016

private def moves017 : List LeafMove := [
]

private theorem ok017 :
    verifySharpSliceList 6 7 0x10004b 26 21 2 [3, 28, 44, 52, 44]
      moves017 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node017 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 2 [3, 28, 44, 52, 44] :=
  nodeCovered_of_slice ok017

private def moves018 : List LeafMove := [
]

private theorem ok018 :
    verifySharpSliceList 6 7 0x10004b 26 21 2 [3, 28, 44, 52, 28]
      moves018 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node018 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 2 [3, 28, 44, 52, 28] :=
  nodeCovered_of_slice ok018

end IndependentCoreHeavy0009
