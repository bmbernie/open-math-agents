import IndependentCoreTightLeafTable
import IndependentCoreTightReplay

namespace IndependentCoreTightLeaves064

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves064 : List LeafMove := [
]

private theorem ok064 :
    verifyTightSeed ⟨27, 0x82412406d, 16⟩ moves064 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked064 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x82412406d, 16⟩ := tightSeedCovered_of_checked ok064

private def moves065 : List LeafMove := [
  ⟨0x169a49966, 0x111a0b2132984354d840, 16, 0xa5b902c684317⟩,
]

private theorem ok065 :
    verifyTightSeed ⟨27, 0x448284a0d, 16⟩ moves065 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked065 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x448284a0d, 16⟩ := tightSeedCovered_of_checked ok065

private def moves066 : List LeafMove := [
  ⟨0x343cc83c3, 0x280e06406285cb91d0c0, 37, 0x64108752ca39b⟩,
  ⟨0x343cc1a5a, 0x282a02c14215cb91d0c0, 34, 0x6410587239cab⟩,
  ⟨0x161ac9696, 0x281a04c0c295cb50d840, 58, 0x59364ca02187b⟩,
]

private theorem ok066 :
    verifyTightSeed ⟨27, 0xa0810096d, 16⟩ moves066 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked066 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0xa0810096d, 16⟩ := tightSeedCovered_of_checked ok066

private def moves067 : List LeafMove := [
]

private theorem ok067 :
    verifyTightSeed ⟨27, 0x9080244ad, 16⟩ moves067 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked067 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x9080244ad, 16⟩ := tightSeedCovered_of_checked ok067


end IndependentCoreTightLeaves064
