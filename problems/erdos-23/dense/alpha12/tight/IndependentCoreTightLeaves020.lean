import IndependentCoreTightLeafTable
import IndependentCoreTightReplay

namespace IndependentCoreTightLeaves020

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves020 : List LeafMove := [
  ⟨0x33c3ccc3, 0x300c0e0392c13d89cc00, 51, 0x54ba971086c32⟩,
]

private theorem ok020 :
    verifyTightSeed ⟨27, 0xc0020c873, 16⟩ moves020 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked020 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0xc0020c873, 16⟩ := tightSeedCovered_of_checked ok020

private def moves021 : List LeafMove := [
]

private theorem ok021 :
    verifyTightSeed ⟨27, 0xa08012263, 17⟩ moves021 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked021 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0xa08012263, 17⟩ := tightSeedCovered_of_checked ok021

private def moves022 : List LeafMove := [
  ⟨0x1669a1c69, 0x20a503439011ad2b5840, 62, 0x45ca8210769b3⟩,
]

private theorem ok022 :
    verifyTightSeed ⟨27, 0x82410c073, 16⟩ moves022 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked022 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x82410c073, 16⟩ := tightSeedCovered_of_checked ok022

private def moves023 : List LeafMove := [
  ⟨0x161ac6969, 0x282603052165cb50d840, 44, 0x45a2187906cb3⟩,
]

private theorem ok023 :
    verifyTightSeed ⟨27, 0xa0801056d, 16⟩ moves023 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked023 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0xa0801056d, 16⟩ := tightSeedCovered_of_checked ok023


end IndependentCoreTightLeaves020
