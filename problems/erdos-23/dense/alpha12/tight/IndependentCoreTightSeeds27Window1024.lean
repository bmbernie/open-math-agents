import IndependentCoreTails9
import IndependentCoreTightLeafTable
import IndependentCoreTightLeaves016
import IndependentCoreTightLeaves020
import IndependentCoreTightLeaves024
import IndependentCoreTightReplay

namespace IndependentCoreTightSeeds27Window1024

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def seeds : List SharpTailSeed := [
  ⟨27, 0xa0810016d, 17⟩,
  ⟨27, 0x828012663, 16⟩,
  ⟨27, 0x84801604b, 17⟩,
  ⟨27, 0xc0020c873, 16⟩,
  ⟨27, 0xa08012263, 17⟩,
  ⟨27, 0x82410c073, 16⟩,
  ⟨27, 0xa0801056d, 16⟩,
  ⟨27, 0x84028c615, 16⟩,
]

private theorem same : tightSeeds 27 (IndependentCoreTails9.window1024.map TailMove.ordered) = seeds := by decide +kernel

theorem checked : ∀ seed ∈ tightSeeds 27 (IndependentCoreTails9.window1024.map TailMove.ordered),
    TightSeedCovered IndependentCoreTightLeafData.table seed := by
  rw [same]
  refine tightSeedsCovered_cons IndependentCoreTightLeaves016.checked017 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves016.checked018 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves016.checked019 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves020.checked020 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves020.checked021 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves020.checked022 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves020.checked023 ?_
  refine tightSeedsCovered_cons IndependentCoreTightLeaves024.checked024 ?_
  exact tightSeedsCovered_nil IndependentCoreTightLeafData.table

end IndependentCoreTightSeeds27Window1024
