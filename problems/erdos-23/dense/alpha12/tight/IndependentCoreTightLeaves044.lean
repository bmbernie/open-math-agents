import IndependentCoreTightLeafTable
import IndependentCoreTightReplay

namespace IndependentCoreTightLeaves044

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves044 : List LeafMove := [
]

private theorem ok044 :
    verifyTightSeed ⟨27, 0x8181040ad, 17⟩ moves044 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked044 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x8181040ad, 17⟩ := tightSeedCovered_of_checked ok044

private def moves045 : List LeafMove := [
  ⟨0x126969c3c, 0x20b2018394916d2b4840, 42, 0x64a0519728c3b⟩,
  ⟨0x33c3cc3c, 0x20b2018394c13d89cc00, 29, 0x657104c9328ba⟩,
]

private theorem ok045 :
    verifyTightSeed ⟨27, 0x82800d073, 16⟩ moves045 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked045 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x82800d073, 16⟩ := tightSeedCovered_of_checked ok045

private def moves046 : List LeafMove := [
  ⟨0x1683c6969, 0x20a40b452469c86c5840, 45, 0x5468a10c2b973⟩,
  ⟨0x12c3c3c69, 0x20a40b458439c86e4840, 45, 0x645b930728ac1⟩,
  ⟨0x3c3c3c3c, 0x20b009c58439c86e4c00, 17, 0x6541320c7a98b⟩,
]

private theorem ok046 :
    verifyTightSeed ⟨27, 0x820311263, 16⟩ moves046 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked046 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x820311263, 16⟩ := tightSeedCovered_of_checked ok046

private def moves047 : List LeafMove := [
  ⟨0x169692c96, 0x211904c390229ad4d840, 41, 0x5630c241879ab⟩,
]

private theorem ok047 :
    verifyTightSeed ⟨27, 0x84410c0ad, 16⟩ moves047 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked047 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x84410c0ad, 16⟩ := tightSeedCovered_of_checked ok047


end IndependentCoreTightLeaves044
