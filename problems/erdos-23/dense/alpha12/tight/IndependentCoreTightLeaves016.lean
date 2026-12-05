import IndependentCoreTightLeafTable
import IndependentCoreTightReplay

namespace IndependentCoreTightLeaves016

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves016 : List LeafMove := [
]

private theorem ok016 :
    verifyTightSeed ⟨27, 0x81410c12d, 16⟩ moves016 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked016 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x81410c12d, 16⟩ := tightSeedCovered_of_checked ok016

private def moves017 : List LeafMove := [
]

private theorem ok017 :
    verifyTightSeed ⟨27, 0xa0810016d, 17⟩ moves017 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked017 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0xa0810016d, 17⟩ := tightSeedCovered_of_checked ok017

private def moves018 : List LeafMove := [
  ⟨0x16a1c6969, 0x20a603052969c82d5840, 48, 0x5486ca02193b7⟩,
  ⟨0x16a16c969, 0x20a6030529c9682d5840, 48, 0x5496ca02183b7⟩,
  ⟨0x1661ac969, 0x20a6030529c9a82b5840, 48, 0x5498ca02163b7⟩,
]

private theorem ok018 :
    verifyTightSeed ⟨27, 0x828012663, 16⟩ moves018 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked018 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x828012663, 16⟩ := tightSeedCovered_of_checked ok018

private def moves019 : List LeafMove := [
  ⟨0x166aa5969, 0x212603053851a34b5840, 28, 0x416587b0ca923⟩,
]

private theorem ok019 :
    verifyTightSeed ⟨27, 0x84801604b, 17⟩ moves019 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked019 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x84801604b, 17⟩ := tightSeedCovered_of_checked ok019


end IndependentCoreTightLeaves016
