import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0000

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves034 : List LeafMove := [
  ⟨0x7e38e0f2f5, 0xd40581e7878f038000, 1890, 0x6354ca9870b21⟩,
  ⟨0x7e38e0f2d7, 0x5c0581e7878f038000, 3504, 0x634ac109875b2⟩,
]

private theorem ok034 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 15, 11]
      moves034 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node034 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 15, 11] :=
  nodeCovered_of_slice ok034

private def moves035 : List LeafMove := [
  ⟨0x7e38e0f1f9, 0xe40381e7878f038000, 1930, 0x6354ca9870b21⟩,
  ⟨0x7e38e0f1f3, 0xcc0381e7878f038000, 2162, 0x6ca35498710b2⟩,
  ⟨0x7e38e0f1db, 0x6c0381e7878f038000, 3519, 0x63c4a109875b2⟩,
  ⟨0x7e38e0f1d7, 0x5c0381e7878f038000, 3671, 0x643ca2198705b⟩,
  ⟨0x7e38e0f1cf, 0x3c0381e7878f038000, 5117, 0x63ca98721054b⟩,
]

private theorem ok035 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 15, 7]
      moves035 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node035 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 15, 7] :=
  nodeCovered_of_slice ok035

private def moves037 : List LeafMove := [
]

private theorem ok037 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 11, 60]
      moves037 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node037 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 11, 60] :=
  nodeCovered_of_slice ok037

private def moves038 : List LeafMove := [
  ⟨0x7e38e0bdc7, 0x1c1b8167878f038000, 3520, 0x6b54398710ac2⟩,
]

private theorem ok038 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 11, 55]
      moves038 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node038 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 11, 55] :=
  nodeCovered_of_slice ok038

private def moves039 : List LeafMove := [
  ⟨0x7e38e0bd57, 0x5c1a8167878f038000, 1952, 0x645cb39870a21⟩,
  ⟨0x7e38e0bd4f, 0x3c1a8167878f038000, 1890, 0x6354bc9870a21⟩,
]

private theorem ok039 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 11, 53]
      moves039 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node039 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 11, 53] :=
  nodeCovered_of_slice ok039

private def moves040 : List LeafMove := [
]

private theorem ok040 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 11, 52]
      moves040 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node040 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 11, 52] :=
  nodeCovered_of_slice ok040

private def moves041 : List LeafMove := [
]

private theorem ok041 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 11, 51]
      moves041 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node041 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 11, 51] :=
  nodeCovered_of_slice ok041

private def moves042 : List LeafMove := [
  ⟨0x7e38e0b767, 0x9c0e8167878f038000, 1889, 0x6345cb9870a21⟩,
]

private theorem ok042 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 11, 29]
      moves042 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node042 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 11, 29] :=
  nodeCovered_of_slice ok042

private def moves043 : List LeafMove := [
  ⟨0x7e38e0b5f5, 0xd40b8167878f038000, 1952, 0x645bc39870a21⟩,
  ⟨0x7e38e0b5ed, 0xb40b8167878f038000, 1889, 0x6354bc9870a21⟩,
  ⟨0x7e38e0b5e7, 0x9c0b8167878f038000, 2168, 0x6cb54398710a2⟩,
  ⟨0x7e38e0b5d7, 0x5c0b8167878f038000, 3508, 0x643cb109875a2⟩,
  ⟨0x7e38e0b5cf, 0x3c0b8167878f038000, 3504, 0x634cb109875a2⟩,
]

private theorem ok043 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 11, 23]
      moves043 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node043 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 11, 23] :=
  nodeCovered_of_slice ok043

private def moves044 : List LeafMove := [
]

private theorem ok044 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 11, 21]
      moves044 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node044 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 11, 21] :=
  nodeCovered_of_slice ok044

private def moves045 : List LeafMove := [
  ⟨0x7e38e0b3f5, 0xd4078167878f038000, 1890, 0x6354cb9870a21⟩,
  ⟨0x7e38e0b3d7, 0x5c078167878f038000, 3504, 0x634bc109875a2⟩,
]

private theorem ok045 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 11, 15]
      moves045 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node045 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 11, 15] :=
  nodeCovered_of_slice ok045

private def moves046 : List LeafMove := [
  ⟨0x7e38e0b1f7, 0xdc038167878f038000, 3520, 0x6c54398710ab2⟩,
]

private theorem ok046 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 11, 7]
      moves046 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node046 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 11, 7] :=
  nodeCovered_of_slice ok046

end IndependentCoreHeavy0000
