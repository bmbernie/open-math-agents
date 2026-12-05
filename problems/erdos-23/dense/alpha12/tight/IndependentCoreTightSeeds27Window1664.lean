import IndependentCoreTails9
import IndependentCoreTightLeafTable
import IndependentCoreTightLeaves048
import IndependentCoreTightLeaves052
import IndependentCoreTightLeaves056
import IndependentCoreTightLeaves060
import IndependentCoreTightLeaves064
import IndependentCoreTightReplay

namespace IndependentCoreTightSeeds27Window1664

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def seeds : List SharpTailSeed := [
  ⟨27, 0x81410a2a5, 16⟩,
  ⟨27, 0xa0804096d, 16⟩,
  ⟨27, 0x8105222a3, 16⟩,
  ⟨27, 0x818022aa3, 16⟩,
  ⟨27, 0x44890068d, 16⟩,
  ⟨27, 0xc0048452d, 16⟩,
  ⟨27, 0x84050a265, 16⟩,
  ⟨27, 0x81801522d, 16⟩,
  ⟨27, 0x840580473, 16⟩,
  ⟨27, 0x81800d215, 17⟩,
  ⟨27, 0xa080085b3, 16⟩,
  ⟨27, 0x81211412d, 16⟩,
  ⟨27, 0x84800e0ad, 16⟩,
  ⟨27, 0x811120aa3, 16⟩,
  ⟨27, 0x82412406d, 16⟩,
  ⟨27, 0x448284a0d, 16⟩,
]

private theorem same : tightSeeds 27 (IndependentCoreTails9.window1664.map TailMove.ordered) = seeds := by decide +kernel

theorem checked : ∀ seed ∈ tightSeeds 27 (IndependentCoreTails9.window1664.map TailMove.ordered),
    TightSeedCovered IndependentCoreTightLeafData.table seed := by
  rw [same]
  refine tightSeedsCovered_cons IndependentCoreTightLeaves048.checked050 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves048.checked051 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves052.checked052 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves052.checked053 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves052.checked054 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves052.checked055 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves056.checked056 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves056.checked057 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves056.checked058 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves056.checked059 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves060.checked060 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves060.checked061 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves060.checked062 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves060.checked063 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves064.checked064 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves064.checked065 ?_
  exact tightSeedsCovered_nil IndependentCoreTightLeafData.table

end IndependentCoreTightSeeds27Window1664
