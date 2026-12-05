import IndependentCoreTightLeafTable
import IndependentCoreTightReplay

namespace IndependentCoreTightLeaves056

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves056 : List LeafMove := [
  ⟨0x1692c9696, 0x211814c2c899c854d840, 56, 0x56327410cba98⟩,
  ⟨0x1692c5a96, 0x211814c34859c854d840, 57, 0x56327410cba98⟩,
]

private theorem ok056 :
    verifyTightSeed ⟨27, 0x84050a265, 16⟩ moves056 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked056 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x84050a265, 16⟩ := tightSeedCovered_of_checked ok056

private def moves057 : List LeafMove := [
  ⟨0x125a5ac3c, 0x2072018594a85b52c840, 67, 0x7632451089bac⟩,
]

private theorem ok057 :
    verifyTightSeed ⟨27, 0x81801522d, 16⟩ moves057 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked057 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x81801522d, 16⟩ := tightSeedCovered_of_checked ok057

private def moves058 : List LeafMove := [
]

private theorem ok058 :
    verifyTightSeed ⟨27, 0x840580473, 16⟩ moves058 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked058 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x840580473, 16⟩ := tightSeedCovered_of_checked ok058

private def moves059 : List LeafMove := [
]

private theorem ok059 :
    verifyTightSeed ⟨27, 0x81800d215, 17⟩ moves059 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked059 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x81800d215, 17⟩ := tightSeedCovered_of_checked ok059


end IndependentCoreTightLeaves056
