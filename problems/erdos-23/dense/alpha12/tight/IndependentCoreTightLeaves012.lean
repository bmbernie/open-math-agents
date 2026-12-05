import IndependentCoreTightLeafTable
import IndependentCoreTightReplay

namespace IndependentCoreTightLeaves012

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves012 : List LeafMove := [
]

private theorem ok012 :
    verifyTightSeed ⟨27, 0x828042663, 16⟩ moves012 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked012 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x828042663, 16⟩ := tightSeedCovered_of_checked ok012

private def moves013 : List LeafMove := [
  ⟨0x33cc3cc3, 0x204d06439031cd89cc00, 19, 0x49a8b6510c732⟩,
]

private theorem ok013 :
    verifyTightSeed ⟨27, 0x81410c073, 16⟩ moves013 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked013 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x81410c073, 16⟩ := tightSeedCovered_of_checked ok013

private def moves014 : List LeafMove := [
]

private theorem ok014 :
    verifyTightSeed ⟨27, 0x84209460b, 16⟩ moves014 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked014 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x84209460b, 16⟩ := tightSeedCovered_of_checked ok014

private def moves015 : List LeafMove := [
  ⟨0x3c33c3cc, 0x14320e4061c43a764c00, 12, 0x6a1320c8b9754⟩,
]

private theorem ok015 :
    verifyTightSeed ⟨27, 0x50830052d, 16⟩ moves015 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked015 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x50830052d, 16⟩ := tightSeedCovered_of_checked ok015


end IndependentCoreTightLeaves012
