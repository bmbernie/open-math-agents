import IndependentCoreTails9
import IndependentCoreTightLeafTable
import IndependentCoreTightLeaves012
import IndependentCoreTightLeaves016
import IndependentCoreTightReplay

namespace IndependentCoreTightSeeds27Window0896

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def seeds : List SharpTailSeed := [
  ⟨27, 0x50830052d, 16⟩,
  ⟨27, 0x81410c12d, 16⟩,
]

private theorem same : tightSeeds 27 (IndependentCoreTails9.window0896.map TailMove.ordered) = seeds := by decide +kernel

theorem checked : ∀ seed ∈ tightSeeds 27 (IndependentCoreTails9.window0896.map TailMove.ordered),
    TightSeedCovered IndependentCoreTightLeafData.table seed := by
  rw [same]
  refine tightSeedsCovered_cons IndependentCoreTightLeaves012.checked015 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves016.checked016 ?_
  exact tightSeedsCovered_nil IndependentCoreTightLeafData.table

end IndependentCoreTightSeeds27Window0896
