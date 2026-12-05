import IndependentCoreTails9
import IndependentCoreTightLeafTable
import IndependentCoreTightReplay

namespace IndependentCoreTightSeeds26Window0512

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def seeds : List SharpTailSeed := [
]

private theorem same : tightSeeds 26 (IndependentCoreTails9.window0512.map TailMove.ordered) = seeds := by decide +kernel

theorem checked : ∀ seed ∈ tightSeeds 26 (IndependentCoreTails9.window0512.map TailMove.ordered),
    TightSeedCovered IndependentCoreTightLeafData.table seed := by
  rw [same]
  exact tightSeedsCovered_nil IndependentCoreTightLeafData.table

end IndependentCoreTightSeeds26Window0512
