import IndependentCoreTightLeafTable
import IndependentCoreTightReplay

namespace IndependentCoreTightLeaves060

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves060 : List LeafMove := [
  ⟨0x33ccc3c3, 0x280e060261c6cd89cc00, 37, 0x6587104a32c9b⟩,
  ⟨0x33cc5a5a, 0x282a02834156cd89cc00, 35, 0x65104879a32cb⟩,
  ⟨0x33cc3c3c, 0x283201838136cd89cc00, 37, 0x6587104932bac⟩,
]

private theorem ok060 :
    verifyTightSeed ⟨27, 0xa080085b3, 16⟩ moves060 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked060 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0xa080085b3, 16⟩ := tightSeedCovered_of_checked ok060

private def moves061 : List LeafMove := [
  ⟨0x343c85a3c, 0x207081c550548b91d0c0, 27, 0x4670518cb329a⟩,
]

private theorem ok061 :
    verifyTightSeed ⟨27, 0x81211412d, 16⟩ moves061 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked061 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x81211412d, 16⟩ := tightSeedCovered_of_checked ok061

private def moves062 : List LeafMove := [
  ⟨0x343896c3c, 0x2132018398629b11d0c0, 33, 0x647510ca23b98⟩,
]

private theorem ok062 :
    verifyTightSeed ⟨27, 0x84800e0ad, 16⟩ moves062 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked062 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x84800e0ad, 16⟩ := tightSeedCovered_of_checked ok062

private def moves063 : List LeafMove := [
  ⟨0x168699696, 0x205844c8c29a98cc5840, 23, 0x75821649b30ac⟩,
]

private theorem ok063 :
    verifyTightSeed ⟨27, 0x811120aa3, 16⟩ moves063 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked063 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x811120aa3, 16⟩ := tightSeedCovered_of_checked ok063


end IndependentCoreTightLeaves060
