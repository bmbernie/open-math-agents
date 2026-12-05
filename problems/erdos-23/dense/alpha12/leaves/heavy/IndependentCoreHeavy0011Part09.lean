import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0011

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves079 : List LeafMove := [
  ⟨0x7e07e076f8, 0xe00d80f7887f038000, 10294, 0x86974310b52ca⟩,
  ⟨0x7e07e076ec, 0xb00d80f7887f038000, 9852, 0x9786210b35c4a⟩,
  ⟨0x7e07e076e9, 0xa40d80f7887f038000, 10665, 0x86970b31ac452⟩,
  ⟨0x7e07e076e5, 0x940d80f7887f038000, 10890, 0x860971b2a43c5⟩,
  ⟨0x7e07e076e3, 0x8c0d80f7887f038000, 10852, 0x869710bac5243⟩,
  ⟨0x7e07e076dc, 0x700d80f7887f038000, 10713, 0x869724310bca5⟩,
  ⟨0x7e07e076d9, 0x640d80f7887f038000, 12306, 0x8697431b2ac5⟩,
  ⟨0x7e07e076cd, 0x340d80f7887f038000, 12313, 0x8697231b4ac5⟩,
  ⟨0x7e07e076cb, 0x2c0d80f7887f038000, 10040, 0x1086973ba24c5⟩,
  ⟨0x7e07e076c7, 0x1c0d80f7887f038000, 10201, 0x108697b243ca5⟩,
]

private theorem ok079 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 7, 27]
      moves079 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node079 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 7, 27] :=
  nodeCovered_of_slice ok079

private def moves080 : List LeafMove := [
  ⟨0x7e07e0767a, 0xe80c80f7887f038000, 10264, 0x97860143c2a5b⟩,
  ⟨0x7e07e07679, 0xe40c80f7887f038000, 7446, 0x97086c43b521a⟩,
  ⟨0x7e07e0766e, 0xb80c80f7887f038000, 9852, 0x9786021c34b5a⟩,
  ⟨0x7e07e0766b, 0xac0c80f7887f038000, 10665, 0x86970c31ab542⟩,
  ⟨0x7e07e07667, 0x9c0c80f7887f038000, 10802, 0x86097c21a543b⟩,
  ⟨0x7e07e0765e, 0x780c80f7887f038000, 10713, 0x869704321cba5⟩,
  ⟨0x7e07e0765b, 0x6c0c80f7887f038000, 12306, 0x8697431c2ab5⟩,
  ⟨0x7e07e0764f, 0x3c0c80f7887f038000, 12310, 0x8697321c4ba5⟩,
]

private theorem ok080 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 7, 25]
      moves080 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node080 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 7, 25] :=
  nodeCovered_of_slice ok080

private def moves081 : List LeafMove := [
  ⟨0x7e07e073f8, 0xe00780f7887f038000, 9984, 0x97862103bc54a⟩,
  ⟨0x7e07e073f1, 0xc40780f7887f038000, 10802, 0x86097b21a354c⟩,
  ⟨0x7e07e073d9, 0x640780f7887f038000, 12310, 0x8697321b4ca5⟩,
  ⟨0x7e07e073d3, 0x4c0780f7887f038000, 10217, 0x108697b24c3a5⟩,
  ⟨0x7e07e073cb, 0x2c0780f7887f038000, 4567, 0x97108632bac54⟩,
  ⟨0x7e07e073c7, 0x1c0780f7887f038000, 10908, 0x8697210bca354⟩,
]

private theorem ok081 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 7, 15]
      moves081 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node081 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 7, 15] :=
  nodeCovered_of_slice ok081

private def moves082 : List LeafMove := [
  ⟨0x7e07e072fc, 0xf00580f7887f038000, 9693, 0x9786c1023ba54⟩,
  ⟨0x7e07e072f9, 0xe40580f7887f038000, 10199, 0x97860c31ba542⟩,
  ⟨0x7e07e072f5, 0xd40580f7887f038000, 10890, 0x860972c1a54b3⟩,
  ⟨0x7e07e072f3, 0xcc0580f7887f038000, 10852, 0x869710cab3254⟩,
  ⟨0x7e07e072dd, 0x740580f7887f038000, 12313, 0x8697132c4ab5⟩,
  ⟨0x7e07e072db, 0x6c0580f7887f038000, 10040, 0x1086973ca24b5⟩,
  ⟨0x7e07e072d7, 0x5c0580f7887f038000, 10217, 0x108697c23b4a5⟩,
  ⟨0x7e07e072cf, 0x3c0580f7887f038000, 4567, 0x97108632cab54⟩,
]

private theorem ok082 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 7, 11]
      moves082 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node082 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 7, 11] :=
  nodeCovered_of_slice ok082

private def moves083 : List LeafMove := [
  ⟨0x7e07e071f9, 0xe40380f7887f038000, 10921, 0x8609721cba543⟩,
  ⟨0x7e07e071db, 0x6c0380f7887f038000, 10201, 0x108697c243ba5⟩,
  ⟨0x7e07e071cf, 0x3c0380f7887f038000, 10908, 0x8697210cba354⟩,
]

private theorem ok083 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 7, 7]
      moves083 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node083 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 7, 7] :=
  nodeCovered_of_slice ok083

end IndependentCoreHeavy0011
