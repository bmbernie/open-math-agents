import IndependentCoreTails9
import IndependentCoreTightLeafTable
import IndependentCoreTightLeaves004
import IndependentCoreTightReplay

namespace IndependentCoreTightSeeds26Window1408

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def seeds : List SharpTailSeed := [
  ⟨26, 0x84800ca0b, 16⟩,
  ⟨26, 0x848084a0b, 16⟩,
]

private theorem same : tightSeeds 26 (IndependentCoreTails9.window1408.map TailMove.ordered) = seeds := by decide +kernel

theorem checked : ∀ seed ∈ tightSeeds 26 (IndependentCoreTails9.window1408.map TailMove.ordered),
    TightSeedCovered IndependentCoreTightLeafData.table seed := by
  rw [same]
  refine tightSeedsCovered_cons IndependentCoreTightLeaves004.checked005 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves004.checked006 ?_
  exact tightSeedsCovered_nil IndependentCoreTightLeafData.table

end IndependentCoreTightSeeds26Window1408
