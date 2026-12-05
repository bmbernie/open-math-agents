import IndependentCoreTightLeafTable
import IndependentCoreTightReplay

namespace IndependentCoreTightLeaves048

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves048 : List LeafMove := [
  ⟨0x169629c3c, 0x207201a192942ad4d840, 55, 0x5632840197bca⟩,
]

private theorem ok048 :
    verifyTightSeed ⟨27, 0x81808492d, 16⟩ moves048 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked048 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x81808492d, 16⟩ := tightSeedCovered_of_checked ok048

private def moves049 : List LeafMove := [
]

private theorem ok049 :
    verifyTightSeed ⟨27, 0x418501265, 16⟩ moves049 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked049 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x418501265, 16⟩ := tightSeedCovered_of_checked ok049

private def moves050 : List LeafMove := [
  ⟨0x16969863c, 0x207101c2c88a98d4d840, 25, 0x75862149acb30⟩,
]

private theorem ok050 :
    verifyTightSeed ⟨27, 0x81410a2a5, 16⟩ moves050 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked050 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x81410a2a5, 16⟩ := tightSeedCovered_of_checked ok050

private def moves051 : List LeafMove := [
  ⟨0x3438c9696, 0x281a0490c295cb11d0c0, 38, 0x6410758a923bc⟩,
]

private theorem ok051 :
    verifyTightSeed ⟨27, 0xa0804096d, 16⟩ moves051 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked051 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0xa0804096d, 16⟩ := tightSeedCovered_of_checked ok051


end IndependentCoreTightLeaves048
