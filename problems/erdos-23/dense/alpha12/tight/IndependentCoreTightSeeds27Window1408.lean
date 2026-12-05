import IndependentCoreTails9
import IndependentCoreTightLeafTable
import IndependentCoreTightLeaves032
import IndependentCoreTightLeaves036
import IndependentCoreTightReplay

namespace IndependentCoreTightSeeds27Window1408

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def seeds : List SharpTailSeed := [
  ⟨27, 0x28491404b, 16⟩,
  ⟨27, 0x84800ca0b, 17⟩,
  ⟨27, 0x811094623, 16⟩,
  ⟨27, 0x848084a0b, 17⟩,
  ⟨27, 0x82800c52d, 16⟩,
  ⟨27, 0x81410c0ad, 16⟩,
]

private theorem same : tightSeeds 27 (IndependentCoreTails9.window1408.map TailMove.ordered) = seeds := by decide +kernel

theorem checked : ∀ seed ∈ tightSeeds 27 (IndependentCoreTails9.window1408.map TailMove.ordered),
    TightSeedCovered IndependentCoreTightLeafData.table seed := by
  rw [same]
  refine tightSeedsCovered_cons IndependentCoreTightLeaves032.checked033 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves032.checked034 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves032.checked035 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves036.checked036 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves036.checked037 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves036.checked038 ?_
  exact tightSeedsCovered_nil IndependentCoreTightLeafData.table

end IndependentCoreTightSeeds27Window1408
