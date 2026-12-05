import IndependentCoreTails9
import IndependentCoreTightLeafTable
import IndependentCoreTightLeaves008
import IndependentCoreTightReplay

namespace IndependentCoreTightSeeds26Window1664

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def seeds : List SharpTailSeed := [
  ⟨26, 0x81800d215, 16⟩,
]

private theorem same : tightSeeds 26 (IndependentCoreTails9.window1664.map TailMove.ordered) = seeds := by decide +kernel

theorem checked : ∀ seed ∈ tightSeeds 26 (IndependentCoreTails9.window1664.map TailMove.ordered),
    TightSeedCovered IndependentCoreTightLeafData.table seed := by
  rw [same]
  refine tightSeedsCovered_cons IndependentCoreTightLeaves008.checked010 ?_
  exact tightSeedsCovered_nil IndependentCoreTightLeafData.table

end IndependentCoreTightSeeds26Window1664
