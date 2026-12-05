import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0010

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves008 : List LeafMove := [
  ⟨0x371cb34e23, 0x28c3c0e86c5cb818000, 11298, 0x67c43258ba910⟩,
  ⟨0x371cb34d23, 0x28c3a0e86c5cb818000, 8870, 0x627c4598ba310⟩,
  ⟨0x371cb34b23, 0x28c360e86c5cb818000, 8870, 0x627c35a8b9410⟩,
  ⟨0x371cb34723, 0x28c2e0e86c5cb818000, 8871, 0x627c43b8a9510⟩,
  ⟨0x371cb2cd23, 0x28c3a0d86c5cb818000, 8870, 0x627c35b8a9410⟩,
  ⟨0x371cb1cd23, 0x28c3a0b86c5cb818000, 8871, 0x627c43a8b9510⟩,
  ⟨0x371c72cd23, 0x28c3a0d85c5cb818000, 8871, 0x627c4398ba510⟩,
]

private theorem ok008 :
    verifySharpSliceList 6 7 0x1044b 26 20 4 [3, 28, 28]
      moves008 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node008 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x1044b, 20⟩ 4 [3, 28, 28] :=
  nodeCovered_of_slice ok008

end IndependentCoreHeavy0010
