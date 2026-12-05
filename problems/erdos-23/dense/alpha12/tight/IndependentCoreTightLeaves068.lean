import IndependentCoreTightLeafTable
import IndependentCoreTightReplay

namespace IndependentCoreTightLeaves068

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves068 : List LeafMove := [
  ⟨0x343c83c3c, 0x213081c390328b91d0c0, 32, 0x641075ca23b98⟩,
]

private theorem ok068 :
    verifyTightSeed ⟨27, 0x84210c0ad, 16⟩ moves068 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked068 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x84210c0ad, 16⟩ := tightSeedCovered_of_checked ok068


end IndependentCoreTightLeaves068
