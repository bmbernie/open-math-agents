import IndependentCoreTightLeafTable
import IndependentCoreTightReplay

namespace IndependentCoreTightLeaves036

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves036 : List LeafMove := [
]

private theorem ok036 :
    verifyTightSeed ⟨27, 0x848084a0b, 17⟩ moves036 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked036 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x848084a0b, 17⟩ := tightSeedCovered_of_checked ok036

private def moves037 : List LeafMove := [
  ⟨0x3c33cc3c, 0x20b2018391c43a764c00, 52, 0x56324c1087ab9⟩,
]

private theorem ok037 :
    verifyTightSeed ⟨27, 0x82800c52d, 16⟩ moves037 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked037 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x82800c52d, 16⟩ := tightSeedCovered_of_checked ok037

private def moves038 : List LeafMove := [
  ⟨0x169692c96, 0x205904c390229ad4d840, 65, 0x54a861c072b93⟩,
  ⟨0x169692c5a, 0x206902c390229ad4d840, 61, 0x458ac12067b93⟩,
  ⟨0x3c3c3cc3, 0x204d06439032ca764c00, 24, 0x95810a46b32c7⟩,
]

private theorem ok038 :
    verifyTightSeed ⟨27, 0x81410c0ad, 16⟩ moves038 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked038 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x81410c0ad, 16⟩ := tightSeedCovered_of_checked ok038

private def moves039 : List LeafMove := [
]

private theorem ok039 :
    verifyTightSeed ⟨27, 0x88412408b, 17⟩ moves039 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked039 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x88412408b, 17⟩ := tightSeedCovered_of_checked ok039


end IndependentCoreTightLeaves036
