import IndependentCoreTails9
import IndependentCoreTightLeafTable
import IndependentCoreTightLeaves036
import IndependentCoreTightLeaves040
import IndependentCoreTightLeaves044
import IndependentCoreTightLeaves048
import IndependentCoreTightReplay

namespace IndependentCoreTightSeeds27Window1536

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def seeds : List SharpTailSeed := [
  ⟨27, 0x88412408b, 17⟩,
  ⟨27, 0x820309265, 16⟩,
  ⟨27, 0xc0040c873, 16⟩,
  ⟨27, 0x81210c12d, 16⟩,
  ⟨27, 0x84800c615, 17⟩,
  ⟨27, 0x8181040ad, 17⟩,
  ⟨27, 0x82800d073, 16⟩,
  ⟨27, 0x820311263, 16⟩,
  ⟨27, 0x84410c0ad, 16⟩,
  ⟨27, 0x81808492d, 16⟩,
  ⟨27, 0x418501265, 16⟩,
]

private theorem same : tightSeeds 27 (IndependentCoreTails9.window1536.map TailMove.ordered) = seeds := by decide +kernel

theorem checked : ∀ seed ∈ tightSeeds 27 (IndependentCoreTails9.window1536.map TailMove.ordered),
    TightSeedCovered IndependentCoreTightLeafData.table seed := by
  rw [same]
  refine tightSeedsCovered_cons IndependentCoreTightLeaves036.checked039 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves040.checked040 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves040.checked041 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves040.checked042 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves040.checked043 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves044.checked044 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves044.checked045 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves044.checked046 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves044.checked047 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves048.checked048 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves048.checked049 ?_
  exact tightSeedsCovered_nil IndependentCoreTightLeafData.table

end IndependentCoreTightSeeds27Window1536
