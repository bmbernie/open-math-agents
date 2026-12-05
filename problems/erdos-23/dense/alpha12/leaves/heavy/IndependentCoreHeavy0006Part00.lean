import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0006

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves006 : List LeafMove := [
  ⟨0x7e38e07e78, 0xe01c90e7878f038000, 3842, 0x65437ba98c021⟩,
  ⟨0x7e38e07e5a, 0x681c90e7878f038000, 5996, 0x64375ab98c012⟩,
  ⟨0x7e38e07e59, 0x641c90e7878f038000, 6097, 0x6437a5b980c21⟩,
  ⟨0x7e38e07e4e, 0x381c90e7878f038000, 8237, 0x637a54b98c210⟩,
  ⟨0x7e38e07e4b, 0x2c1c90e7878f038000, 8297, 0x637a54b098c12⟩,
  ⟨0x7e38e07e47, 0x1c1c90e7878f038000, 11228, 0x67543ba980c21⟩,
]

private theorem ok006 :
    verifySharpSliceList 6 7 0x8b 26 22 1 [7, 56, 56, 56, 7, 57]
      moves006 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node006 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x8b, 22⟩ 1 [7, 56, 56, 56, 7, 57] :=
  nodeCovered_of_slice ok006

private def moves007 : List LeafMove := [
  ⟨0x7e38e07e39, 0xe41c10e7878f038000, 3842, 0x65437ca98b021⟩,
  ⟨0x7e38e07e1b, 0x6c1c10e7878f038000, 6013, 0x6437ca598b102⟩,
  ⟨0x7e38e07e0f, 0x3c1c10e7878f038000, 8235, 0x637a54c98b210⟩,
]

private theorem ok007 :
    verifySharpSliceList 6 7 0x8b 26 22 1 [7, 56, 56, 56, 7, 56]
      moves007 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node007 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x8b, 22⟩ 1 [7, 56, 56, 56, 7, 56] :=
  nodeCovered_of_slice ok007

private def moves008 : List LeafMove := [
  ⟨0x7e38e076f8, 0xe00d90e7878f038000, 6013, 0x6437ba598c102⟩,
  ⟨0x7e38e076ec, 0xb00d90e7878f038000, 8236, 0x637a54b98c210⟩,
  ⟨0x7e38e076e9, 0xa40d90e7878f038000, 8296, 0x6375a4b098c12⟩,
  ⟨0x7e38e076e5, 0x940d90e7878f038000, 11187, 0x67ba435980c12⟩,
  ⟨0x7e38e076e3, 0x8c0d90e7878f038000, 11287, 0x67b543a9810c2⟩,
  ⟨0x7e38e076dc, 0x700d90e7878f038000, 6415, 0x6437ba985c210⟩,
  ⟨0x7e38e076d9, 0x640d90e7878f038000, 6477, 0x6437ba9805c12⟩,
  ⟨0x7e38e076cd, 0x340d90e7878f038000, 8766, 0x6374ab0985c12⟩,
  ⟨0x7e38e076cb, 0x2c0d90e7878f038000, 8838, 0x637a4b10985c2⟩,
  ⟨0x7e38e076c7, 0x1c0d90e7878f038000, 11507, 0x67b43a10985c2⟩,
]

private theorem ok008 :
    verifySharpSliceList 6 7 0x8b 26 22 1 [7, 56, 56, 56, 7, 27]
      moves008 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node008 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x8b, 22⟩ 1 [7, 56, 56, 56, 7, 27] :=
  nodeCovered_of_slice ok008

private def moves009 : List LeafMove := [
  ⟨0x7e38e0767a, 0xe80c90e7878f038000, 5996, 0x64375ac98b102⟩,
  ⟨0x7e38e07679, 0xe40c90e7878f038000, 6097, 0x6437a5c980b21⟩,
  ⟨0x7e38e0766e, 0xb80c90e7878f038000, 8236, 0x637a45c98b021⟩,
  ⟨0x7e38e0766b, 0xac0c90e7878f038000, 8296, 0x6374a5c098b12⟩,
  ⟨0x7e38e07667, 0x9c0c90e7878f038000, 11219, 0x675ac43980b21⟩,
  ⟨0x7e38e0765e, 0x780c90e7878f038000, 6415, 0x6437ca985b021⟩,
  ⟨0x7e38e0765b, 0x6c0c90e7878f038000, 6477, 0x6437ca9805b12⟩,
  ⟨0x7e38e0764f, 0x3c0c90e7878f038000, 8765, 0x6374ac0985b21⟩,
]

private theorem ok009 :
    verifySharpSliceList 6 7 0x8b 26 22 1 [7, 56, 56, 56, 7, 25]
      moves009 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node009 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x8b, 22⟩ 1 [7, 56, 56, 56, 7, 25] :=
  nodeCovered_of_slice ok009

private def moves010 : List LeafMove := [
  ⟨0x7e38e073f8, 0xe00790e7878f038000, 8235, 0x637a54b98c210⟩,
  ⟨0x7e38e073f1, 0xc40790e7878f038000, 11219, 0x673ab54980c21⟩,
  ⟨0x7e38e073d9, 0x640790e7878f038000, 8765, 0x6374ab0985c21⟩,
  ⟨0x7e38e073d3, 0x4c0790e7878f038000, 11546, 0x6743ab10985c2⟩,
  ⟨0x7e38e073cb, 0x2c0790e7878f038000, 9180, 0x637ab109854c2⟩,
  ⟨0x7e38e073c7, 0x1c0790e7878f038000, 11829, 0x673ab9821054c⟩,
]

private theorem ok010 :
    verifySharpSliceList 6 7 0x8b 26 22 1 [7, 56, 56, 56, 7, 15]
      moves010 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node010 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x8b, 22⟩ 1 [7, 56, 56, 56, 7, 15] :=
  nodeCovered_of_slice ok010

private def moves011 : List LeafMove := [
  ⟨0x7e38e072fc, 0xf00590e7878f038000, 8237, 0x637a54c98b102⟩,
  ⟨0x7e38e072f9, 0xe40590e7878f038000, 8297, 0x637a54c098b12⟩,
  ⟨0x7e38e072f5, 0xd40590e7878f038000, 11187, 0x67ca543980b21⟩,
  ⟨0x7e38e072f3, 0xcc0590e7878f038000, 11287, 0x67c354a9810b2⟩,
  ⟨0x7e38e072dd, 0x740590e7878f038000, 8766, 0x6374ac0985b21⟩,
  ⟨0x7e38e072db, 0x6c0590e7878f038000, 8838, 0x637a4c10985b2⟩,
  ⟨0x7e38e072d7, 0x5c0590e7878f038000, 11546, 0x6734ac10985b2⟩,
  ⟨0x7e38e072cf, 0x3c0590e7878f038000, 9180, 0x637ac109854b2⟩,
]

private theorem ok011 :
    verifySharpSliceList 6 7 0x8b 26 22 1 [7, 56, 56, 56, 7, 11]
      moves011 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node011 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x8b, 22⟩ 1 [7, 56, 56, 56, 7, 11] :=
  nodeCovered_of_slice ok011

private def moves012 : List LeafMove := [
  ⟨0x7e38e071f9, 0xe40390e7878f038000, 11228, 0x67543ca980b21⟩,
  ⟨0x7e38e071db, 0x6c0390e7878f038000, 11507, 0x67c43a10985b2⟩,
  ⟨0x7e38e071cf, 0x3c0390e7878f038000, 11829, 0x673ac9821054b⟩,
]

private theorem ok012 :
    verifySharpSliceList 6 7 0x8b 26 22 1 [7, 56, 56, 56, 7, 7]
      moves012 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node012 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x8b, 22⟩ 1 [7, 56, 56, 56, 7, 7] :=
  nodeCovered_of_slice ok012

end IndependentCoreHeavy0006
