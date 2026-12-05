import IndependentCoreTails9
import IndependentCoreTightLeafTable
import IndependentCoreTightLeaves008
import IndependentCoreTightLeaves012
import IndependentCoreTightReplay

namespace IndependentCoreTightSeeds27Window0640

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def seeds : List SharpTailSeed := [
  ⟨27, 0x82800a663, 16⟩,
  ⟨27, 0x828042663, 16⟩,
]

private theorem same : tightSeeds 27 (IndependentCoreTails9.window0640.map TailMove.ordered) = seeds := by decide +kernel

theorem checked : ∀ seed ∈ tightSeeds 27 (IndependentCoreTails9.window0640.map TailMove.ordered),
    TightSeedCovered IndependentCoreTightLeafData.table seed := by
  rw [same]
  refine tightSeedsCovered_cons IndependentCoreTightLeaves008.checked011 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves012.checked012 ?_
  exact tightSeedsCovered_nil IndependentCoreTightLeafData.table

end IndependentCoreTightSeeds27Window0640
