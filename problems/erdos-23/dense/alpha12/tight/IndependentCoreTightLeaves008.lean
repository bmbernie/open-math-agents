import IndependentCoreTightLeafTable
import IndependentCoreTightReplay

namespace IndependentCoreTightLeaves008

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves008 : List LeafMove := [
  ⟨0x125c3ca5a, 0x212a028351c83592c840, 10, 0x308c54a16b792⟩,
]

private theorem ok008 :
    verifyTightSeed ⟨26, 0x84800c615, 16⟩ moves008 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked008 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨26, 0x84800c615, 16⟩ := tightSeedCovered_of_checked ok008

private def moves009 : List LeafMove := [
  ⟨0x125ac3c3c, 0x207201c19032cb52c840, 3, 0xb523764c80a19⟩,
]

private theorem ok009 :
    verifyTightSeed ⟨26, 0x8181040ad, 16⟩ moves009 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked009 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨26, 0x8181040ad, 16⟩ := tightSeedCovered_of_checked ok009

private def moves010 : List LeafMove := [
]

private theorem ok010 :
    verifyTightSeed ⟨26, 0x81800d215, 16⟩ moves010 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked010 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨26, 0x81800d215, 16⟩ := tightSeedCovered_of_checked ok010

private def moves011 : List LeafMove := [
]

private theorem ok011 :
    verifyTightSeed ⟨27, 0x82800a663, 16⟩ moves011 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked011 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x82800a663, 16⟩ := tightSeedCovered_of_checked ok011


end IndependentCoreTightLeaves008
