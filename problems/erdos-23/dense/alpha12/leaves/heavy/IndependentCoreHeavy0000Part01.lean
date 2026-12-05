import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0000

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves017 : List LeafMove := [
  ⟨0x7e38e1b1ed, 0xb4038367878f038000, 1929, 0x6354ca9870b21⟩,
  ⟨0x7e38e1b1e7, 0x9c038367878f038000, 2162, 0x6ac54398710b2⟩,
  ⟨0x7e38e1b1cf, 0x3c038367878f038000, 3519, 0x63a4c109875b2⟩,
]

private theorem ok017 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 27, 7]
      moves017 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node017 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 27, 7] :=
  nodeCovered_of_slice ok017

private def moves019 : List LeafMove := [
]

private theorem ok019 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 25, 46]
      moves019 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node019 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 25, 46] :=
  nodeCovered_of_slice ok019

private def moves020 : List LeafMove := [
  ⟨0x7e38e199e7, 0x9c138327878f038000, 1974, 0x65cb439870a21⟩,
  ⟨0x7e38e199cf, 0x3c138327878f038000, 1946, 0x635cb49870a21⟩,
]

private theorem ok020 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 25, 39]
      moves020 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node020 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 25, 39] :=
  nodeCovered_of_slice ok020

private def moves021 : List LeafMove := [
]

private theorem ok021 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 25, 38]
      moves021 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node021 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 25, 38] :=
  nodeCovered_of_slice ok021

private def moves022 : List LeafMove := [
  ⟨0x7e38e193e7, 0x9c078327878f038000, 1946, 0x635bc49870a21⟩,
]

private theorem ok022 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 25, 15]
      moves022 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node022 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 25, 15] :=
  nodeCovered_of_slice ok022

private def moves023 : List LeafMove := [
]

private theorem ok023 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 25, 7]
      moves023 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node023 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 25, 7] :=
  nodeCovered_of_slice ok023

private def moves025 : List LeafMove := [
  ⟨0x7e38e0fe47, 0x1c1c81e7878f038000, 1930, 0x6354ba9870c21⟩,
]

private theorem ok025 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 15, 57]
      moves025 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node025 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 15, 57] :=
  nodeCovered_of_slice ok025

private def moves026 : List LeafMove := [
]

private theorem ok026 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 15, 56]
      moves026 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node026 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 15, 56] :=
  nodeCovered_of_slice ok026

private def moves027 : List LeafMove := [
  ⟨0x7e38e0fcd5, 0x541981e7878f038000, 1889, 0x6453ab9870c12⟩,
  ⟨0x7e38e0fccd, 0x341981e7878f038000, 1890, 0x6354ba9870c12⟩,
  ⟨0x7e38e0fcc7, 0x1c1981e7878f038000, 2162, 0x6ba35498710c2⟩,
]

private theorem ok027 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 15, 51]
      moves027 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node027 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 15, 51] :=
  nodeCovered_of_slice ok027

private def moves028 : List LeafMove := [
  ⟨0x7e38e0fc57, 0x5c1881e7878f038000, 1946, 0x643ca59870b21⟩,
  ⟨0x7e38e0fc4f, 0x3c1881e7878f038000, 1974, 0x63ca549870b21⟩,
]

private theorem ok028 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 15, 49]
      moves028 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node028 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 15, 49] :=
  nodeCovered_of_slice ok028

private def moves029 : List LeafMove := [
  ⟨0x7e38e0f6e5, 0x940d81e7878f038000, 1952, 0x634ab59870c12⟩,
  ⟨0x7e38e0f6c7, 0x1c0d81e7878f038000, 3519, 0x63b4a109875c2⟩,
]

private theorem ok029 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 15, 27]
      moves029 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node029 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 15, 27] :=
  nodeCovered_of_slice ok029

private def moves030 : List LeafMove := [
  ⟨0x7e38e0f667, 0x9c0c81e7878f038000, 1946, 0x635ac49870b21⟩,
]

private theorem ok030 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 15, 25]
      moves030 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node030 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 15, 25] :=
  nodeCovered_of_slice ok030

private def moves031 : List LeafMove := [
  ⟨0x7e38e0f5f1, 0xc40b81e7878f038000, 1946, 0x643ba59870c21⟩,
  ⟨0x7e38e0f5e9, 0xa40b81e7878f038000, 1946, 0x634ab59870c21⟩,
  ⟨0x7e38e0f5e3, 0x8c0b81e7878f038000, 2168, 0x6ba43598710c2⟩,
  ⟨0x7e38e0f5d3, 0x4c0b81e7878f038000, 3504, 0x643ba109875c2⟩,
  ⟨0x7e38e0f5cb, 0x2c0b81e7878f038000, 3504, 0x634ab109875c2⟩,
  ⟨0x7e38e0f5c7, 0x1c0b81e7878f038000, 3671, 0x643ba2198705c⟩,
]

private theorem ok031 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 15, 23]
      moves031 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node031 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 15, 23] :=
  nodeCovered_of_slice ok031

private def moves032 : List LeafMove := [
  ⟨0x7e38e0f4f5, 0xd40981e7878f038000, 1889, 0x6453ac9870b21⟩,
  ⟨0x7e38e0f4ed, 0xb40981e7878f038000, 1952, 0x635ac49870b21⟩,
  ⟨0x7e38e0f4e7, 0x9c0981e7878f038000, 2168, 0x6ca53498710b2⟩,
  ⟨0x7e38e0f4d7, 0x5c0981e7878f038000, 3504, 0x643ca109875b2⟩,
  ⟨0x7e38e0f4cf, 0x3c0981e7878f038000, 3508, 0x634ca109875b2⟩,
]

private theorem ok032 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 15, 19]
      moves032 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node032 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 15, 19] :=
  nodeCovered_of_slice ok032

private def moves033 : List LeafMove := [
  ⟨0x7e38e0f3f1, 0xc40781e7878f038000, 1974, 0x63ba549870c21⟩,
  ⟨0x7e38e0f3d3, 0x4c0781e7878f038000, 3508, 0x634ba109875c2⟩,
  ⟨0x7e38e0f3c7, 0x1c0781e7878f038000, 5117, 0x63ba98721054c⟩,
]

private theorem ok033 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 15, 15]
      moves033 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node033 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 15, 15] :=
  nodeCovered_of_slice ok033

end IndependentCoreHeavy0000
