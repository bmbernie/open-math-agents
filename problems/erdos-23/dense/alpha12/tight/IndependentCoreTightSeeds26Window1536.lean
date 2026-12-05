import IndependentCoreTails9
import IndependentCoreTightLeafTable
import IndependentCoreTightLeaves004
import IndependentCoreTightLeaves008
import IndependentCoreTightReplay

namespace IndependentCoreTightSeeds26Window1536

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def seeds : List SharpTailSeed := [
  ⟨26, 0x88412408b, 16⟩,
  ⟨26, 0x84800c615, 16⟩,
  ⟨26, 0x8181040ad, 16⟩,
]

private theorem same : tightSeeds 26 (IndependentCoreTails9.window1536.map TailMove.ordered) = seeds := by decide +kernel

theorem checked : ∀ seed ∈ tightSeeds 26 (IndependentCoreTails9.window1536.map TailMove.ordered),
    TightSeedCovered IndependentCoreTightLeafData.table seed := by
  rw [same]
  refine tightSeedsCovered_cons IndependentCoreTightLeaves004.checked007 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves008.checked008 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves008.checked009 ?_
  exact tightSeedsCovered_nil IndependentCoreTightLeafData.table

end IndependentCoreTightSeeds26Window1536
