import IndependentCoreTightLeafTable
import IndependentCoreTightReplay

namespace IndependentCoreTightLeaves004

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves004 : List LeafMove := [
  ⟨0x16ac169a5, 0x211485453068138d5840, 6, 0x96073cb84a215⟩,
]

private theorem ok004 :
    verifyTightSeed ⟨26, 0x84211420b, 16⟩ moves004 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked004 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨26, 0x84211420b, 16⟩ := tightSeedCovered_of_checked ok004

private def moves005 : List LeafMove := [
  ⟨0x3cc3c3c3, 0x210e060272c8338e4c00, 7, 0xa8c7326b94105⟩,
  ⟨0x35c3ca5a, 0x212a028352c8338acc00, 8, 0x3210bc89a6754⟩,
  ⟨0x33c3cc3c, 0x2132018392c83389cc00, 7, 0x68b732ac94105⟩,
]

private theorem ok005 :
    verifyTightSeed ⟨26, 0x84800ca0b, 16⟩ moves005 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked005 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨26, 0x84800ca0b, 16⟩ := tightSeedCovered_of_checked ok005

private def moves006 : List LeafMove := [
  ⟨0x16ac295a5, 0x21160520b298238d5840, 39, 0x408b1936ac752⟩,
  ⟨0x166a49969, 0x212603213298434b5840, 0, 0x60538794a2c1b⟩,
]

private theorem ok006 :
    verifyTightSeed ⟨26, 0x848084a0b, 16⟩ moves006 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked006 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨26, 0x848084a0b, 16⟩ := tightSeedCovered_of_checked ok006

private def moves007 : List LeafMove := [
  ⟨0x16ac925c3, 0x220d0648b022938d5840, 9, 0x3c18a29b60754⟩,
  ⟨0x166a949a5, 0x221505493042934b5840, 4, 0xb0652a8941c37⟩,
]

private theorem ok007 :
    verifyTightSeed ⟨26, 0x88412408b, 16⟩ moves007 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked007 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨26, 0x88412408b, 16⟩ := tightSeedCovered_of_checked ok007


end IndependentCoreTightLeaves004
