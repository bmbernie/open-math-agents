import IndependentCoreTightLeafTable
import IndependentCoreTightReplay

namespace IndependentCoreTightLeaves052

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves052 : List LeafMove := [
  ⟨0x3c4835a3c, 0x207011c9485a390a70c0, 59, 0x45361820bc9a7⟩,
  ⟨0x34c1ac33c, 0x207011c868caa82e50c0, 47, 0x645137c2a089b⟩,
  ⟨0x3485aa53c, 0x207011c8a8aaa8ac50c0, 18, 0x7406c912583ab⟩,
  ⟨0x16a49a596, 0x205814c8a8aa988d5840, 18, 0x5614ab32780c9⟩,
  ⟨0x168699696, 0x205814c8c89a98cc5840, 22, 0x7582164b930ac⟩,
  ⟨0x12c3cc35a, 0x206812c868cac86e4840, 59, 0x671438029abc5⟩,
]

private theorem ok052 :
    verifyTightSeed ⟨27, 0x8105222a3, 16⟩ moves052 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked052 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x8105222a3, 16⟩ := tightSeedCovered_of_checked ok052

private def moves053 : List LeafMove := [
  ⟨0x168699696, 0x205a0488ca9a98cc5840, 30, 0x57219864ca30b⟩,
]

private theorem ok053 :
    verifyTightSeed ⟨27, 0x818022aa3, 16⟩ moves053 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked053 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x818022aa3, 16⟩ := tightSeedCovered_of_checked ok053

private def moves054 : List LeafMove := [
  ⟨0x3c1c3c16a, 0x112a234021ca3390f0c0, 66, 0x5416320978acb⟩,
]

private theorem ok054 :
    verifyTightSeed ⟨27, 0x44890068d, 16⟩ moves054 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked054 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x44890068d, 16⟩ := tightSeedCovered_of_checked ok054

private def moves055 : List LeafMove := [
  ⟨0x16962c996, 0x301814a131c42ad4d840, 60, 0x65283b1047ac9⟩,
]

private theorem ok055 :
    verifyTightSeed ⟨27, 0xc0048452d, 16⟩ moves055 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked055 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0xc0048452d, 16⟩ := tightSeedCovered_of_checked ok055


end IndependentCoreTightLeaves052
