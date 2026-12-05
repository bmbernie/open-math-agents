import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0008

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves008 : List LeafMove := [
  ⟨0x371cb348f3, 0xcc518e86c5cb818000, 11191, 0x67bc542a89310⟩,
  ⟨0x371cb348eb, 0xac518e86c5cb818000, 11191, 0x67bc53298a410⟩,
  ⟨0x371cb348db, 0x6c518e86c5cb818000, 11185, 0x67c243b8a9510⟩,
  ⟨0x371cb2c8f3, 0xcc518d86c5cb818000, 11222, 0x6732b5ca98410⟩,
  ⟨0x371cb1c8f3, 0xcc518b86c5cb818000, 11245, 0x67432bca89510⟩,
  ⟨0x371c72c8f3, 0xcc518d85c5cb818000, 11245, 0x67432bc98a510⟩,
]

private theorem ok008 :
    verifySharpSliceList 6 7 0x84b 26 21 4 [3, 28, 28]
      moves008 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node008 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x84b, 21⟩ 4 [3, 28, 28] :=
  nodeCovered_of_slice ok008

end IndependentCoreHeavy0008
