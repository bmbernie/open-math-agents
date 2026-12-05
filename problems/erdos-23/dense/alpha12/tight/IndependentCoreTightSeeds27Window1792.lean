import IndependentCoreTails9
import IndependentCoreTightLeafTable
import IndependentCoreTightLeaves064
import IndependentCoreTightLeaves068
import IndependentCoreTightReplay

namespace IndependentCoreTightSeeds27Window1792

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def seeds : List SharpTailSeed := [
  ⟨27, 0xa0810096d, 16⟩,
  ⟨27, 0x9080244ad, 16⟩,
  ⟨27, 0x84210c0ad, 16⟩,
]

private theorem same : tightSeeds 27 (IndependentCoreTails9.window1792.map TailMove.ordered) = seeds := by decide +kernel

theorem checked : ∀ seed ∈ tightSeeds 27 (IndependentCoreTails9.window1792.map TailMove.ordered),
    TightSeedCovered IndependentCoreTightLeafData.table seed := by
  rw [same]
  refine tightSeedsCovered_cons IndependentCoreTightLeaves064.checked066 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves064.checked067 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves068.checked068 ?_
  exact tightSeedsCovered_nil IndependentCoreTightLeafData.table

end IndependentCoreTightSeeds27Window1792
