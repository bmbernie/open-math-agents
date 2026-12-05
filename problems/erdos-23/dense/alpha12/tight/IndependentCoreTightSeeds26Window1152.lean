import IndependentCoreTails9
import IndependentCoreTightLeafTable
import IndependentCoreTightLeaves000
import IndependentCoreTightLeaves004
import IndependentCoreTightReplay

namespace IndependentCoreTightSeeds26Window1152

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def seeds : List SharpTailSeed := [
  ⟨26, 0xc04104073, 16⟩,
  ⟨26, 0x84211420b, 16⟩,
]

private theorem same : tightSeeds 26 (IndependentCoreTails9.window1152.map TailMove.ordered) = seeds := by decide +kernel

theorem checked : ∀ seed ∈ tightSeeds 26 (IndependentCoreTails9.window1152.map TailMove.ordered),
    TightSeedCovered IndependentCoreTightLeafData.table seed := by
  rw [same]
  refine tightSeedsCovered_cons IndependentCoreTightLeaves000.checked003 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves004.checked004 ?_
  exact tightSeedsCovered_nil IndependentCoreTightLeafData.table

end IndependentCoreTightSeeds26Window1152
