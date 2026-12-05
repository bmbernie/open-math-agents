import IndependentCoreTightLeafTable
import IndependentCoreTightReplay

namespace IndependentCoreTightLeaves024

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves024 : List LeafMove := [
]

private theorem ok024 :
    verifyTightSeed ⟨27, 0x84028c615, 16⟩ moves024 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked024 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x84028c615, 16⟩ := tightSeedCovered_of_checked ok024

private def moves025 : List LeafMove := [
  ⟨0x3cc3c1669, 0x30250340d011cc6e70c0, 20, 0x246581ba09c73⟩,
  ⟨0x1669a5aa5, 0x301505415051ad2b5840, 20, 0x19ba8265047c3⟩,
]

private theorem ok025 :
    verifyTightSeed ⟨27, 0xc04104073, 17⟩ moves025 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked025 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0xc04104073, 17⟩ := tightSeedCovered_of_checked ok025

private def moves026 : List LeafMove := [
  ⟨0x161a69cc3, 0x300c0e0392946b50d840, 46, 0x4519ba2076c38⟩,
  ⟨0x125aa5cc3, 0x300c0e039254ab52c840, 21, 0x460572ba83c91⟩,
  ⟨0x3c33ccc3, 0x300c0e0392c43a764c00, 50, 0x5632410789cba⟩,
]

private theorem ok026 :
    verifyTightSeed ⟨27, 0xc0020c92d, 16⟩ moves026 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked026 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0xc0020c92d, 16⟩ := tightSeedCovered_of_checked ok026

private def moves027 : List LeafMove := [
  ⟨0x16929c669, 0x30240b02c9ca9854d840, 52, 0x458690ba123c7⟩,
  ⟨0x3c3cc33c, 0x3030098269cac8764c00, 26, 0x751086493ba2c⟩,
]

private theorem ok027 :
    verifyTightSeed ⟨27, 0xc0020a6a5, 16⟩ moves027 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked027 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0xc0020a6a5, 16⟩ := tightSeedCovered_of_checked ok027


end IndependentCoreTightLeaves024
