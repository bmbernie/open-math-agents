import IndependentCoreTails9
import IndependentCoreTightLeafTable
import IndependentCoreTightLeaves000
import IndependentCoreTightReplay

namespace IndependentCoreTightSeeds26Window1024

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def seeds : List SharpTailSeed := [
  ⟨26, 0xa0810016d, 16⟩,
  ⟨26, 0x84801604b, 16⟩,
  ⟨26, 0xa08012263, 16⟩,
]

private theorem same : tightSeeds 26 (IndependentCoreTails9.window1024.map TailMove.ordered) = seeds := by decide +kernel

theorem checked : ∀ seed ∈ tightSeeds 26 (IndependentCoreTails9.window1024.map TailMove.ordered),
    TightSeedCovered IndependentCoreTightLeafData.table seed := by
  rw [same]
  refine tightSeedsCovered_cons IndependentCoreTightLeaves000.checked000 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves000.checked001 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves000.checked002 ?_
  exact tightSeedsCovered_nil IndependentCoreTightLeafData.table

end IndependentCoreTightSeeds26Window1024
