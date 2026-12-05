import IndependentCoreTightLeafTable
import IndependentCoreTightReplay

namespace IndependentCoreTightLeaves028

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves028 : List LeafMove := [
]

private theorem ok028 :
    verifyTightSeed ⟨27, 0x84211420b, 17⟩ moves028 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked028 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x84211420b, 17⟩ := tightSeedCovered_of_checked ok028

private def moves029 : List LeafMove := [
  ⟨0x161a69cc3, 0x300c0e0992916b50d840, 43, 0x54b0719628ac3⟩,
]

private theorem ok029 :
    verifyTightSeed ⟨27, 0xc0022486d, 16⟩ moves029 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked029 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0xc0022486d, 16⟩ := tightSeedCovered_of_checked ok029

private def moves030 : List LeafMove := [
  ⟨0x3c33ccc3, 0x300c0e2191c43a764c00, 40, 0x689a107532bc4⟩,
]

private theorem ok030 :
    verifyTightSeed ⟨27, 0xc0028452d, 16⟩ moves030 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked030 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0xc0028452d, 16⟩ := tightSeedCovered_of_checked ok030

private def moves031 : List LeafMove := [
]

private theorem ok031 :
    verifyTightSeed ⟨27, 0x4291006a3, 16⟩ moves031 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked031 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x4291006a3, 16⟩ := tightSeedCovered_of_checked ok031


end IndependentCoreTightLeaves028
