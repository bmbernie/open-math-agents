import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0012

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves006 : List LeafMove := [
  ⟨0x7e381f8e38, 0xe01c0f18778f038000, 2932, 0x6954387acb210⟩,
  ⟨0x7e381f8e19, 0x641c0f18778f038000, 4469, 0x6943875acb021⟩,
  ⟨0x7e381f8e0b, 0x2c1c0f18778f038000, 7165, 0x6398754abc102⟩,
  ⟨0x7e381f8e07, 0x1c1c0f18778f038000, 10003, 0x6987543abc210⟩,
]

private theorem ok006 :
    verifySharpSliceList 6 7 0x73 26 21 1 [7, 56, 56, 7, 56, 56]
      moves006 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node006 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 1 [7, 56, 56, 7, 56, 56] :=
  nodeCovered_of_slice ok006

private def moves007 : List LeafMove := [
  ⟨0x7e381f8678, 0xe00c8f18778f038000, 4469, 0x6943875abc021⟩,
  ⟨0x7e381f866a, 0xa80c8f18778f038000, 7164, 0x6398754acb102⟩,
  ⟨0x7e381f8669, 0xa40c8f18778f038000, 7222, 0x6938754a0cb21⟩,
  ⟨0x7e381f8666, 0x980c8f18778f038000, 10002, 0x6987543abc210⟩,
  ⟨0x7e381f8663, 0x8c0c8f18778f038000, 10052, 0x6987543a0bc12⟩,
  ⟨0x7e381f865a, 0x680c8f18778f038000, 4618, 0x643987acb5102⟩,
  ⟨0x7e381f8659, 0x640c8f18778f038000, 4754, 0x694387a0cb521⟩,
  ⟨0x7e381f864e, 0x380c8f18778f038000, 7378, 0x693874a5cb210⟩,
  ⟨0x7e381f864b, 0x2c0c8f18778f038000, 7416, 0x6398740a5cb12⟩,
  ⟨0x7e381f8647, 0x1c0c8f18778f038000, 10284, 0x698743a0bc521⟩,
]

private theorem ok007 :
    verifySharpSliceList 6 7 0x73 26 21 1 [7, 56, 56, 7, 56, 25]
      moves007 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node007 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 1 [7, 56, 56, 7, 56, 25] :=
  nodeCovered_of_slice ok007

private def moves008 : List LeafMove := [
  ⟨0x7e381f82f8, 0xe0058f18778f038000, 7165, 0x6398754acb102⟩,
  ⟨0x7e381f82f4, 0xd0058f18778f038000, 10002, 0x6987354acb102⟩,
  ⟨0x7e381f82f1, 0xc4058f18778f038000, 10052, 0x6987354a0cb12⟩,
  ⟨0x7e381f82dc, 0x70058f18778f038000, 7378, 0x693874a5bc102⟩,
  ⟨0x7e381f82d9, 0x64058f18778f038000, 7416, 0x6398740a5bc12⟩,
  ⟨0x7e381f82d5, 0x54058f18778f038000, 10283, 0x698743a0cb521⟩,
  ⟨0x7e381f82d3, 0x4c058f18778f038000, 10330, 0x698743a10cb52⟩,
  ⟨0x7e381f82cd, 0x34058f18778f038000, 7645, 0x69387a0cb5421⟩,
  ⟨0x7e381f82cb, 0x2c058f18778f038000, 7682, 0x6398710a54cb2⟩,
  ⟨0x7e381f82c7, 0x1c058f18778f038000, 10486, 0x69873a10cb542⟩,
]

private theorem ok008 :
    verifySharpSliceList 6 7 0x73 26 21 1 [7, 56, 56, 7, 56, 11]
      moves008 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node008 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 1 [7, 56, 56, 7, 56, 11] :=
  nodeCovered_of_slice ok008

private def moves009 : List LeafMove := [
  ⟨0x7e381f81f8, 0xe0038f18778f038000, 10003, 0x6987543acb210⟩,
  ⟨0x7e381f81d9, 0x64038f18778f038000, 10284, 0x698743a0cb521⟩,
  ⟨0x7e381f81cb, 0x2c038f18778f038000, 10486, 0x69873a10bc542⟩,
  ⟨0x7e381f81c7, 0x1c038f18778f038000, 10931, 0x6987a210cb543⟩,
]

private theorem ok009 :
    verifySharpSliceList 6 7 0x73 26 21 1 [7, 56, 56, 7, 56, 7]
      moves009 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node009 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 1 [7, 56, 56, 7, 56, 7] :=
  nodeCovered_of_slice ok009

private def moves010 : List LeafMove := [
]

private theorem ok010 :
    verifySharpSliceList 6 7 0x73 26 21 4 [7, 56, 24]
      moves010 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node010 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 4 [7, 56, 24] :=
  nodeCovered_of_slice ok010

private def moves011 : List LeafMove := [
]

private theorem ok011 :
    verifySharpSliceList 6 7 0x73 26 21 5 [7, 24]
      moves011 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node011 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 5 [7, 24] :=
  nodeCovered_of_slice ok011

private def moves017 : List LeafMove := [
  ⟨0x371c8ecf23, 0x8c1e0d9a35cb818000, 10403, 0x9687b5a32c104⟩,
  ⟨0x371c8ecf13, 0x4c1e0d9a35cb818000, 9588, 0x96874ab32c105⟩,
]

private theorem ok017 :
    verifySharpSliceList 6 7 0x73 26 21 1 [3, 28, 28, 35, 44, 60]
      moves017 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node017 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 1 [3, 28, 28, 35, 44, 60] :=
  nodeCovered_of_slice ok017

private def moves018 : List LeafMove := [
  ⟨0x371c8ecd72, 0xc81a8d9a35cb818000, 10389, 0x968745ba2c130⟩,
  ⟨0x371c8ecd6a, 0xa81a8d9a35cb818000, 10210, 0x9687b35a21c40⟩,
  ⟨0x371c8ecd63, 0x8c1a8d9a35cb818000, 9695, 0x879650ba2c134⟩,
  ⟨0x371c8ecd5a, 0x681a8d9a35cb818000, 9585, 0x9687ba432c105⟩,
  ⟨0x371c8ecd53, 0x4c1a8d9a35cb818000, 9975, 0x9687ab402c135⟩,
  ⟨0x371c8ecd4b, 0x2c1a8d9a35cb818000, 9970, 0x9687b3a02c145⟩,
]

private theorem ok018 :
    verifySharpSliceList 6 7 0x73 26 21 1 [3, 28, 28, 35, 44, 53]
      moves018 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node018 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 1 [3, 28, 28, 35, 44, 53] :=
  nodeCovered_of_slice ok018

private def moves019 : List LeafMove := [
  ⟨0x371c8ecd33, 0xcc1a0d9a35cb818000, 9717, 0x9687c2a453b10⟩,
  ⟨0x371c8ecd2b, 0xac1a0d9a35cb818000, 10168, 0x9687c25a34b10⟩,
  ⟨0x371c8ecd1b, 0x6c1a0d9a35cb818000, 9576, 0x9687ca423b510⟩,
]

private theorem ok019 :
    verifySharpSliceList 6 7 0x73 26 21 1 [3, 28, 28, 35, 44, 52]
      moves019 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node019 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 1 [3, 28, 28, 35, 44, 52] :=
  nodeCovered_of_slice ok019

private def moves020 : List LeafMove := [
  ⟨0x371c8eccf4, 0xd0198d9a35cb818000, 9717, 0x9687b2a453c10⟩,
  ⟨0x371c8eccf1, 0xc4198d9a35cb818000, 10382, 0x8796a4b05c132⟩,
  ⟨0x371c8eccec, 0xb0198d9a35cb818000, 9702, 0x6987b325ac410⟩,
  ⟨0x371c8ecce5, 0x94198d9a35cb818000, 10191, 0x8796ba205c314⟩,
  ⟨0x371c8ecce3, 0x8c198d9a35cb818000, 9490, 0x8796ab105c432⟩,
  ⟨0x371c8eccdc, 0x70198d9a35cb818000, 9584, 0x9687ba432c105⟩,
  ⟨0x371c8eccd5, 0x54198d9a35cb818000, 9742, 0x9687ba2403c51⟩,
  ⟨0x371c8eccd3, 0x4c198d9a35cb818000, 10420, 0x8796a4b1032c5⟩,
  ⟨0x371c8ecccd, 0x34198d9a35cb818000, 9703, 0x9687b32a0c451⟩,
  ⟨0x371c8eccc7, 0x1c198d9a35cb818000, 10224, 0x8796ba21034c5⟩,
]

private theorem ok020 :
    verifySharpSliceList 6 7 0x73 26 21 1 [3, 28, 28, 35, 44, 51]
      moves020 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node020 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 1 [3, 28, 28, 35, 44, 51] :=
  nodeCovered_of_slice ok020

private def moves021 : List LeafMove := [
  ⟨0x371c8ecc76, 0xd8188d9a35cb818000, 10389, 0x968745ca2b031⟩,
  ⟨0x371c8ecc73, 0xcc188d9a35cb818000, 10382, 0x8796a4c05b132⟩,
  ⟨0x371c8ecc6e, 0xb8188d9a35cb818000, 10381, 0x9687c5a32b401⟩,
  ⟨0x371c8ecc67, 0x9c188d9a35cb818000, 9811, 0x879650ca2b431⟩,
  ⟨0x371c8ecc5e, 0x78188d9a35cb818000, 9609, 0x9687a4c32b051⟩,
  ⟨0x371c8ecc57, 0x5c188d9a35cb818000, 9974, 0x9687ac402b531⟩,
  ⟨0x371c8ecc4f, 0x3c188d9a35cb818000, 10181, 0x9687ca032b451⟩,
]

private theorem ok021 :
    verifySharpSliceList 6 7 0x73 26 21 1 [3, 28, 28, 35, 44, 49]
      moves021 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node021 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 1 [3, 28, 28, 35, 44, 49] :=
  nodeCovered_of_slice ok021

private def moves022 : List LeafMove := [
  ⟨0x371c8ecb72, 0xc8168d9a35cb818000, 10381, 0x9687b5a32c410⟩,
  ⟨0x371c8ecb53, 0x4c168d9a35cb818000, 10184, 0x9687ba032c415⟩,
]

private theorem ok022 :
    verifySharpSliceList 6 7 0x73 26 21 1 [3, 28, 28, 35, 44, 45]
      moves022 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node022 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 1 [3, 28, 28, 35, 44, 45] :=
  nodeCovered_of_slice ok022

private def moves023 : List LeafMove := [
  ⟨0x371c8ecb33, 0xcc160d9a35cb818000, 9702, 0x6987c325ab410⟩,
]

private theorem ok023 :
    verifySharpSliceList 6 7 0x73 26 21 1 [3, 28, 28, 35, 44, 44]
      moves023 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node023 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 1 [3, 28, 28, 35, 44, 44] :=
  nodeCovered_of_slice ok023

end IndependentCoreHeavy0012
