import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0012

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves024 : List LeafMove := [
  ⟨0x371c8ec9f8, 0xe0138d9a35cb818000, 10168, 0x9687b35a24c10⟩,
  ⟨0x371c8ec9f1, 0xc4138d9a35cb818000, 9811, 0x879650ba2c431⟩,
  ⟨0x371c8ec9d9, 0x64138d9a35cb818000, 9943, 0x9687b3a024c51⟩,
  ⟨0x371c8ec9d3, 0x4c138d9a35cb818000, 9849, 0x8796ab1024c35⟩,
]

private theorem ok024 :
    verifySharpSliceList 6 7 0x73 26 21 1 [3, 28, 28, 35, 44, 39]
      moves024 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node024 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 1 [3, 28, 28, 35, 44, 39] :=
  nodeCovered_of_slice ok024

private def moves025 : List LeafMove := [
  ⟨0x371c8ec97a, 0xe8128d9a35cb818000, 10210, 0x9687c25a30b41⟩,
  ⟨0x371c8ec973, 0xcc128d9a35cb818000, 10191, 0x8796ca205b314⟩,
  ⟨0x371c8ec95b, 0x6c128d9a35cb818000, 9967, 0x9687c2a03b541⟩,
]

private theorem ok025 :
    verifySharpSliceList 6 7 0x73 26 21 1 [3, 28, 28, 35, 44, 37]
      moves025 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node025 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 1 [3, 28, 28, 35, 44, 37] :=
  nodeCovered_of_slice ok025

private def moves026 : List LeafMove := [
  ⟨0x371c8ec8fc, 0xf0118d9a35cb818000, 10403, 0x9687c5a32b104⟩,
  ⟨0x371c8ec8f5, 0xd4118d9a35cb818000, 9695, 0x879650ca2b134⟩,
  ⟨0x371c8ec8f3, 0xcc118d9a35cb818000, 9490, 0x8796ac105b432⟩,
  ⟨0x371c8ec8dd, 0x74118d9a35cb818000, 10202, 0x9687ca032b514⟩,
  ⟨0x371c8ec8d7, 0x5c118d9a35cb818000, 9691, 0x8796ac102b534⟩,
]

private theorem ok026 :
    verifySharpSliceList 6 7 0x73 26 21 1 [3, 28, 28, 35, 44, 35]
      moves026 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node026 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 1 [3, 28, 28, 35, 44, 35] :=
  nodeCovered_of_slice ok026

private def moves027 : List LeafMove := [
  ⟨0x371c8ec772, 0xc80e8d9a35cb818000, 9609, 0x9687a4b32c150⟩,
  ⟨0x371c8ec763, 0x8c0e8d9a35cb818000, 10202, 0x9687ba032c514⟩,
]

private theorem ok027 :
    verifySharpSliceList 6 7 0x73 26 21 1 [3, 28, 28, 35, 44, 29]
      moves027 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node027 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 1 [3, 28, 28, 35, 44, 29] :=
  nodeCovered_of_slice ok027

private def moves028 : List LeafMove := [
  ⟨0x371c8ec733, 0xcc0e0d9a35cb818000, 9584, 0x9687ca432b105⟩,
]

private theorem ok028 :
    verifySharpSliceList 6 7 0x73 26 21 1 [3, 28, 28, 35, 44, 28]
      moves028 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node028 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 1 [3, 28, 28, 35, 44, 28] :=
  nodeCovered_of_slice ok028

private def moves029 : List LeafMove := [
  ⟨0x371c8ec5f8, 0xe00b8d9a35cb818000, 9576, 0x9687ba432c510⟩,
  ⟨0x371c8ec5f1, 0xc40b8d9a35cb818000, 9974, 0x9687ab402c531⟩,
  ⟨0x371c8ec5e9, 0xa40b8d9a35cb818000, 9967, 0x9687b3a02c541⟩,
  ⟨0x371c8ec5e3, 0x8c0b8d9a35cb818000, 9691, 0x8796ab102c534⟩,
]

private theorem ok029 :
    verifySharpSliceList 6 7 0x73 26 21 1 [3, 28, 28, 35, 44, 23]
      moves029 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node029 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 1 [3, 28, 28, 35, 44, 23] :=
  nodeCovered_of_slice ok029

private def moves030 : List LeafMove := [
  ⟨0x371c8ec57a, 0xe80a8d9a35cb818000, 9585, 0x9687ca423b015⟩,
  ⟨0x371c8ec573, 0xcc0a8d9a35cb818000, 9742, 0x9687ca2403b51⟩,
  ⟨0x371c8ec56b, 0xac0a8d9a35cb818000, 9943, 0x9687c2a034b51⟩,
]

private theorem ok030 :
    verifySharpSliceList 6 7 0x73 26 21 1 [3, 28, 28, 35, 44, 21]
      moves030 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node030 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 1 [3, 28, 28, 35, 44, 21] :=
  nodeCovered_of_slice ok030

private def moves031 : List LeafMove := [
  ⟨0x371c8ec4fc, 0xf0098d9a35cb818000, 9588, 0x96874ac32b105⟩,
  ⟨0x371c8ec4f5, 0xd4098d9a35cb818000, 9975, 0x9687ac402b135⟩,
  ⟨0x371c8ec4f3, 0xcc098d9a35cb818000, 10420, 0x8796a4c1032b5⟩,
  ⟨0x371c8ec4ed, 0xb4098d9a35cb818000, 10184, 0x9687ca032b415⟩,
  ⟨0x371c8ec4e7, 0x9c098d9a35cb818000, 9849, 0x8796ac1024b35⟩,
]

private theorem ok031 :
    verifySharpSliceList 6 7 0x73 26 21 1 [3, 28, 28, 35, 44, 19]
      moves031 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node031 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 1 [3, 28, 28, 35, 44, 19] :=
  nodeCovered_of_slice ok031

private def moves032 : List LeafMove := [
  ⟨0x371c8ec3f1, 0xc4078d9a35cb818000, 10181, 0x9687ba032c451⟩,
]

private theorem ok032 :
    verifySharpSliceList 6 7 0x73 26 21 1 [3, 28, 28, 35, 44, 15]
      moves032 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node032 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 1 [3, 28, 28, 35, 44, 15] :=
  nodeCovered_of_slice ok032

private def moves033 : List LeafMove := [
  ⟨0x371c8ec373, 0xcc068d9a35cb818000, 9703, 0x9687c32a0b451⟩,
]

private theorem ok033 :
    verifySharpSliceList 6 7 0x73 26 21 1 [3, 28, 28, 35, 44, 13]
      moves033 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node033 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 1 [3, 28, 28, 35, 44, 13] :=
  nodeCovered_of_slice ok033

private def moves034 : List LeafMove := [
  ⟨0x371c8ec1f9, 0xe4038d9a35cb818000, 9970, 0x9687c2a03b145⟩,
  ⟨0x371c8ec1f3, 0xcc038d9a35cb818000, 10224, 0x8796ca21034b5⟩,
]

private theorem ok034 :
    verifySharpSliceList 6 7 0x73 26 21 1 [3, 28, 28, 35, 44, 7]
      moves034 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node034 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 1 [3, 28, 28, 35, 44, 7] :=
  nodeCovered_of_slice ok034

end IndependentCoreHeavy0012
