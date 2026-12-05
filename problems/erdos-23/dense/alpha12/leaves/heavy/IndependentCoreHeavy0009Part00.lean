import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0009

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves001 : List LeafMove := [
  ⟨0x7e38e38e07, 0x201c1c0f07878f038000, 2269, 0x6543cba987210⟩,
  ⟨0x7e38e38666, 0x20980c8f07878f038000, 2270, 0x6435cba987021⟩,
  ⟨0x7e38e382f4, 0x20d0058f07878f038000, 2270, 0x6543bca987210⟩,
  ⟨0x7e38e381f8, 0x20e0038f07878f038000, 2269, 0x6543bca987210⟩,
]

private theorem ok001 :
    verifySharpSliceList 6 7 0x10004b 26 21 6 [7]
      moves001 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node001 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 6 [7] :=
  nodeCovered_of_slice ok001

private def moves005 : List LeafMove := [
]

private theorem ok005 :
    verifySharpSliceList 6 7 0x10004b 26 21 3 [3, 60, 28, 44]
      moves005 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node005 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 3 [3, 60, 28, 44] :=
  nodeCovered_of_slice ok005

private def moves006 : List LeafMove := [
]

private theorem ok006 :
    verifySharpSliceList 6 7 0x10004b 26 21 3 [3, 60, 28, 28]
      moves006 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node006 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 3 [3, 60, 28, 28] :=
  nodeCovered_of_slice ok006

private def moves009 : List LeafMove := [
]

private theorem ok009 :
    verifySharpSliceList 6 7 0x10004b 26 21 3 [3, 28, 60, 44]
      moves009 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node009 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 3 [3, 28, 60, 44] :=
  nodeCovered_of_slice ok009

private def moves010 : List LeafMove := [
]

private theorem ok010 :
    verifySharpSliceList 6 7 0x10004b 26 21 3 [3, 28, 60, 28]
      moves010 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node010 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 3 [3, 28, 60, 28] :=
  nodeCovered_of_slice ok010

end IndependentCoreHeavy0009
