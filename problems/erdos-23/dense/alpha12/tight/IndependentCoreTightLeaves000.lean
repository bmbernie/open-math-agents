import IndependentCoreTightLeafTable
import IndependentCoreTightReplay

namespace IndependentCoreTightLeaves000

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves000 : List LeafMove := [
  ⟨0x161acc3c3, 0x280e064060c5cb50d840, 2, 0x364ca10758b92⟩,
  ⟨0x161aca5a5, 0x28160540a0a5cb50d840, 2, 0x364ca20857b91⟩,
  ⟨0x161ac9696, 0x281a04c0c095cb50d840, 2, 0x264b930875ca1⟩,
  ⟨0x161ac6969, 0x282603412065cb50d840, 2, 0x264ca30875b91⟩,
  ⟨0x161ac5a5a, 0x282a02c14055cb50d840, 2, 0x364b920857ca1⟩,
  ⟨0x161ac3c3c, 0x283201c18035cb50d840, 2, 0x364b910758ca2⟩,
]

private theorem ok000 :
    verifyTightSeed ⟨26, 0xa0810016d, 16⟩ moves000 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked000 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨26, 0xa0810016d, 16⟩ := tightSeedCovered_of_checked ok000

private def moves001 : List LeafMove := [
  ⟨0x33cc3c3c, 0x213201859831c389cc00, 2, 0xc10874965b32a⟩,
]

private theorem ok001 :
    verifyTightSeed ⟨26, 0x84801604b, 16⟩ moves001 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked001 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨26, 0x84801604b, 16⟩ := tightSeedCovered_of_checked ok001

private def moves002 : List LeafMove := [
  ⟨0x16a1c6969, 0x282603052869c82d5840, 1, 0x274ca308695b1⟩,
]

private theorem ok002 :
    verifyTightSeed ⟨26, 0xa08012263, 16⟩ moves002 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked002 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨26, 0xa08012263, 16⟩ := tightSeedCovered_of_checked ok002

private def moves003 : List LeafMove := [
  ⟨0x1669a4996, 0x301904c13041ad2b5840, 7, 0x4279ba30c8651⟩,
  ⟨0x1669a1cc3, 0x300d06419011ad2b5840, 5, 0x4273ba90c8651⟩,
]

private theorem ok003 :
    verifyTightSeed ⟨26, 0xc04104073, 16⟩ moves003 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked003 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨26, 0xc04104073, 16⟩ := tightSeedCovered_of_checked ok003


end IndependentCoreTightLeaves000
