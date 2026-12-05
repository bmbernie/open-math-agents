import IndependentCoreTails9
import IndependentCoreTightLeafTable
import IndependentCoreTightLeaves024
import IndependentCoreTightLeaves028
import IndependentCoreTightReplay

namespace IndependentCoreTightSeeds27Window1152

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def seeds : List SharpTailSeed := [
  ⟨27, 0xc04104073, 17⟩,
  ⟨27, 0xc0020c92d, 16⟩,
  ⟨27, 0xc0020a6a5, 16⟩,
  ⟨27, 0x84211420b, 17⟩,
  ⟨27, 0xc0022486d, 16⟩,
  ⟨27, 0xc0028452d, 16⟩,
  ⟨27, 0x4291006a3, 16⟩,
]

private theorem same : tightSeeds 27 (IndependentCoreTails9.window1152.map TailMove.ordered) = seeds := by decide +kernel

theorem checked : ∀ seed ∈ tightSeeds 27 (IndependentCoreTails9.window1152.map TailMove.ordered),
    TightSeedCovered IndependentCoreTightLeafData.table seed := by
  rw [same]
  refine tightSeedsCovered_cons IndependentCoreTightLeaves024.checked025 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves024.checked026 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves024.checked027 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves028.checked028 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves028.checked029 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves028.checked030 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves028.checked031 ?_
  exact tightSeedsCovered_nil IndependentCoreTightLeafData.table

end IndependentCoreTightSeeds27Window1152
