import IndependentCoreTightLeafTable
import IndependentCoreTightReplay

namespace IndependentCoreTightLeaves040

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves040 : List LeafMove := [
  ⟨0x1683c5a69, 0x20a40b434459c8745840, 64, 0x4560a821cb973⟩,
  ⟨0x1683c3c69, 0x20a40b438439c8745840, 49, 0x45610a8c2b397⟩,
  ⟨0x12c3c3c69, 0x20a40b438439c8764840, 13, 0x645b0397a821c⟩,
  ⟨0x3c3c3c3c, 0x20b009c38439c8764c00, 58, 0x6543210c97a8b⟩,
]

private theorem ok040 :
    verifyTightSeed ⟨27, 0x820309265, 16⟩ moves040 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked040 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x820309265, 16⟩ := tightSeedCovered_of_checked ok040

private def moves041 : List LeafMove := [
  ⟨0x1269a5cc3, 0x300c16039251ad2b4840, 53, 0x54ab86179032c⟩,
  ⟨0x126969cc3, 0x300c160392916d2b4840, 54, 0x54ab86197032c⟩,
]

private theorem ok041 :
    verifyTightSeed ⟨27, 0xc0040c873, 16⟩ moves041 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked041 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0xc0040c873, 16⟩ := tightSeedCovered_of_checked ok041

private def moves042 : List LeafMove := [
  ⟨0x161ac3c3c, 0x207081c39034cb50d840, 11, 0x8406ca327b951⟩,
]

private theorem ok042 :
    verifyTightSeed ⟨27, 0x81210c12d, 16⟩ moves042 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked042 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x81210c12d, 16⟩ := tightSeedCovered_of_checked ok042

private def moves043 : List LeafMove := [
]

private theorem ok043 :
    verifyTightSeed ⟨27, 0x84800c615, 17⟩ moves043 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked043 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x84800c615, 17⟩ := tightSeedCovered_of_checked ok043


end IndependentCoreTightLeaves040
