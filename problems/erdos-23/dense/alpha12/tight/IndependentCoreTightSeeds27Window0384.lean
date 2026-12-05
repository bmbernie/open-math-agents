import IndependentCoreTails9
import IndependentCoreTightLeafTable
import IndependentCoreTightReplay

namespace IndependentCoreTightSeeds27Window0384

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def seeds : List SharpTailSeed := [
]

private theorem same : tightSeeds 27 (IndependentCoreTails9.window0384.map TailMove.ordered) = seeds := by decide +kernel

theorem checked : ∀ seed ∈ tightSeeds 27 (IndependentCoreTails9.window0384.map TailMove.ordered),
    TightSeedCovered IndependentCoreTightLeafData.table seed := by
  rw [same]
  exact tightSeedsCovered_nil IndependentCoreTightLeafData.table

end IndependentCoreTightSeeds27Window0384
