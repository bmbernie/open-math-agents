import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0052

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves006 : List LeafMove := [
  ⟨0x7e381f8e4e, 0x381c8f18778f038000, 7074, 0x6938754bac021⟩,
  ⟨0x7e381f8e4b, 0x2c1c8f18778f038000, 7114, 0x6938754ba0c12⟩,
  ⟨0x7e381f8e47, 0x1c1c8f18778f038000, 9875, 0x6987b543a0c21⟩,
]

private theorem ok006 :
    verifySharpSliceList 6 7 0x73 27 22 1 [7, 56, 56, 7, 56, 57]
      moves006 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node006 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨27, 0x73, 22⟩ 1 [7, 56, 56, 7, 56, 57] :=
  nodeCovered_of_slice ok006

private def moves007 : List LeafMove := [
  ⟨0x7e381f8e0f, 0x3c1c0f18778f038000, 7075, 0x69387c54ab210⟩,
]

private theorem ok007 :
    verifySharpSliceList 6 7 0x73 27 22 1 [7, 56, 56, 7, 56, 56]
      moves007 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node007 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨27, 0x73, 22⟩ 1 [7, 56, 56, 7, 56, 56] :=
  nodeCovered_of_slice ok007

private def moves008 : List LeafMove := [
  ⟨0x7e381f86ec, 0xb00d8f18778f038000, 7076, 0x69387b45ac102⟩,
  ⟨0x7e381f86e9, 0xa40d8f18778f038000, 7115, 0x693874b5a0c12⟩,
  ⟨0x7e381f86e5, 0x940d8f18778f038000, 9874, 0x6987b543a0c21⟩,
  ⟨0x7e381f86e3, 0x8c0d8f18778f038000, 9899, 0x6987b543a10c2⟩,
  ⟨0x7e381f86dc, 0x700d8f18778f038000, 4470, 0x694387ba5c210⟩,
  ⟨0x7e381f86cd, 0x340d8f18778f038000, 7243, 0x639874b0a5c21⟩,
  ⟨0x7e381f86cb, 0x2c0d8f18778f038000, 7282, 0x639874b10a5c2⟩,
  ⟨0x7e381f86c7, 0x1c0d8f18778f038000, 10121, 0x6987b43a10c52⟩,
]

private theorem ok008 :
    verifySharpSliceList 6 7 0x73 27 22 1 [7, 56, 56, 7, 56, 27]
      moves008 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node008 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨27, 0x73, 22⟩ 1 [7, 56, 56, 7, 56, 27] :=
  nodeCovered_of_slice ok008

private def moves009 : List LeafMove := [
  ⟨0x7e381f866e, 0xb80c8f18778f038000, 7076, 0x69387c54ab210⟩,
  ⟨0x7e381f866b, 0xac0c8f18778f038000, 7115, 0x693875c4a0b12⟩,
  ⟨0x7e381f8667, 0x9c0c8f18778f038000, 9873, 0x6987c435a0b21⟩,
  ⟨0x7e381f865e, 0x780c8f18778f038000, 4470, 0x694387ca5b021⟩,
  ⟨0x7e381f864f, 0x3c0c8f18778f038000, 7242, 0x639874c0a5b21⟩,
]

private theorem ok009 :
    verifySharpSliceList 6 7 0x73 27 22 1 [7, 56, 56, 7, 56, 25]
      moves009 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node009 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨27, 0x73, 22⟩ 1 [7, 56, 56, 7, 56, 25] :=
  nodeCovered_of_slice ok009

private def moves010 : List LeafMove := [
  ⟨0x7e381f83f8, 0xe0078f18778f038000, 7075, 0x69387b54ac210⟩,
  ⟨0x7e381f83f1, 0xc4078f18778f038000, 9873, 0x6987b543a0c21⟩,
  ⟨0x7e381f83d9, 0x64078f18778f038000, 7242, 0x639874b0a5c21⟩,
  ⟨0x7e381f83d3, 0x4c078f18778f038000, 10120, 0x6987b43a10c52⟩,
  ⟨0x7e381f83cb, 0x2c078f18778f038000, 7466, 0x69387ba10c542⟩,
  ⟨0x7e381f83c7, 0x1c078f18778f038000, 10369, 0x6987b3a210c54⟩,
]

private theorem ok010 :
    verifySharpSliceList 6 7 0x73 27 22 1 [7, 56, 56, 7, 56, 15]
      moves010 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node010 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨27, 0x73, 22⟩ 1 [7, 56, 56, 7, 56, 15] :=
  nodeCovered_of_slice ok010

private def moves011 : List LeafMove := [
  ⟨0x7e381f82fc, 0xf0058f18778f038000, 7074, 0x6938754cab210⟩,
  ⟨0x7e381f82f9, 0xe4058f18778f038000, 7114, 0x6938754ca0b12⟩,
  ⟨0x7e381f82f5, 0xd4058f18778f038000, 9874, 0x6987c354a0b12⟩,
  ⟨0x7e381f82f3, 0xcc058f18778f038000, 9899, 0x6987c354a10b2⟩,
  ⟨0x7e381f82dd, 0x74058f18778f038000, 7243, 0x639874c0a5b12⟩,
  ⟨0x7e381f82db, 0x6c058f18778f038000, 7282, 0x639874c10a5b2⟩,
  ⟨0x7e381f82d7, 0x5c058f18778f038000, 10120, 0x6987c34a10b52⟩,
  ⟨0x7e381f82cf, 0x3c058f18778f038000, 7466, 0x69387ca10b542⟩,
]

private theorem ok011 :
    verifySharpSliceList 6 7 0x73 27 22 1 [7, 56, 56, 7, 56, 11]
      moves011 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node011 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨27, 0x73, 22⟩ 1 [7, 56, 56, 7, 56, 11] :=
  nodeCovered_of_slice ok011

private def moves012 : List LeafMove := [
  ⟨0x7e381f81f9, 0xe4038f18778f038000, 9875, 0x6987c543a0b21⟩,
  ⟨0x7e381f81db, 0x6c038f18778f038000, 10121, 0x6987c43a10b52⟩,
  ⟨0x7e381f81cf, 0x3c038f18778f038000, 10369, 0x6987c3a210b54⟩,
]

private theorem ok012 :
    verifySharpSliceList 6 7 0x73 27 22 1 [7, 56, 56, 7, 56, 7]
      moves012 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node012 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨27, 0x73, 22⟩ 1 [7, 56, 56, 7, 56, 7] :=
  nodeCovered_of_slice ok012

end IndependentCoreHeavy0052
