import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0010

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves001 : List LeafMove := [
]

private theorem ok001 :
    verifySharpSliceList 6 7 0x1044b 26 20 6 [7]
      moves001 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node001 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x1044b, 20⟩ 6 [7] :=
  nodeCovered_of_slice ok001

private def moves005 : List LeafMove := [
  ⟨0x372cd38e23, 0x28c3c0f0746cb818000, 8861, 0x65743cba98210⟩,
  ⟨0x372cd38d23, 0x28c3a0f0746cb818000, 8861, 0x65742cb9a8310⟩,
  ⟨0x372cd38b23, 0x28c360f0746cb818000, 8861, 0x65732cb8a9410⟩,
  ⟨0x372cd38723, 0x28c2e0f0746cb818000, 11298, 0x67c4325ba9810⟩,
  ⟨0x372cd34e23, 0x28c3c0e8746cb818000, 8861, 0x65742ca9b8310⟩,
  ⟨0x372cd34723, 0x28c2e0e8746cb818000, 8870, 0x627c458ba9310⟩,
  ⟨0x372cd2ce23, 0x28c3c0d8746cb818000, 8861, 0x65732ca8b9410⟩,
  ⟨0x372cd2c723, 0x28c2e0d8746cb818000, 8870, 0x627c359ba8410⟩,
  ⟨0x372cd1ce23, 0x28c3c0b8746cb818000, 11298, 0x67c4325ab9810⟩,
  ⟨0x372cd1cd23, 0x28c3a0b8746cb818000, 8870, 0x627c458ab9310⟩,
  ⟨0x372cd1cb23, 0x28c360b8746cb818000, 8870, 0x627c359ab8410⟩,
  ⟨0x372cd1c723, 0x28c2e0b8746cb818000, 8871, 0x627c43ba98510⟩,
]

private theorem ok005 :
    verifySharpSliceList 6 7 0x1044b 26 20 3 [3, 28, 44, 52]
      moves005 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node005 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x1044b, 20⟩ 3 [3, 28, 44, 52] :=
  nodeCovered_of_slice ok005

private def moves006 : List LeafMove := [
  ⟨0x372cb34e23, 0x28c3c0e86c6cb818000, 8861, 0x65732c98ba410⟩,
  ⟨0x372cb34723, 0x28c2e0e86c6cb818000, 8870, 0x627c35ab98410⟩,
  ⟨0x372cb1cd23, 0x28c3a0b86c6cb818000, 8870, 0x627c35ba98410⟩,
]

private theorem ok006 :
    verifySharpSliceList 6 7 0x1044b 26 20 3 [3, 28, 44, 44]
      moves006 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node006 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x1044b, 20⟩ 3 [3, 28, 44, 44] :=
  nodeCovered_of_slice ok006

private def moves007 : List LeafMove := [
  ⟨0x372c734e23, 0x28c3c0e85c6cb818000, 11298, 0x67c43259ba810⟩,
  ⟨0x372c734d23, 0x28c3a0e85c6cb818000, 8870, 0x627c4589ba310⟩,
  ⟨0x372c734b23, 0x28c360e85c6cb818000, 8870, 0x627c35a9b8410⟩,
  ⟨0x372c734723, 0x28c2e0e85c6cb818000, 8871, 0x627c43b9a8510⟩,
  ⟨0x372c72cd23, 0x28c3a0d85c6cb818000, 8870, 0x627c35b9a8410⟩,
  ⟨0x372c71cd23, 0x28c3a0b85c6cb818000, 8871, 0x627c43a9b8510⟩,
]

private theorem ok007 :
    verifySharpSliceList 6 7 0x1044b 26 20 3 [3, 28, 44, 28]
      moves007 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node007 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x1044b, 20⟩ 3 [3, 28, 44, 28] :=
  nodeCovered_of_slice ok007

end IndependentCoreHeavy0010
