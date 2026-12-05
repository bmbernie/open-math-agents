import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0011

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves070 : List LeafMove := [
  ⟨0x7e07e0b57c, 0xf00a8177887f038000, 10263, 0x97860243c1a5b⟩,
  ⟨0x7e07e0b57a, 0xe80a8177887f038000, 10263, 0x97860134c2b5a⟩,
  ⟨0x7e07e0b579, 0xe40a8177887f038000, 7459, 0x97086c435ba21⟩,
  ⟨0x7e07e0b576, 0xd80a8177887f038000, 9853, 0x9786021c43a5b⟩,
  ⟨0x7e07e0b575, 0xd40a8177887f038000, 10011, 0x97860c24b513a⟩,
  ⟨0x7e07e0b573, 0xcc0a8177887f038000, 10666, 0x86970c41ab532⟩,
  ⟨0x7e07e0b56e, 0xb80a8177887f038000, 9853, 0x9786012c34b5a⟩,
  ⟨0x7e07e0b56d, 0xb40a8177887f038000, 10666, 0x86970c32ba541⟩,
  ⟨0x7e07e0b56b, 0xac0a8177887f038000, 10011, 0x97860c13a524b⟩,
  ⟨0x7e07e0b567, 0x9c0a8177887f038000, 10797, 0x86097c215ba43⟩,
  ⟨0x7e07e0b55e, 0x780a8177887f038000, 10712, 0x869704321cba5⟩,
  ⟨0x7e07e0b55d, 0x740a8177887f038000, 12307, 0x8697342c1ab5⟩,
  ⟨0x7e07e0b55b, 0x6c0a8177887f038000, 12307, 0x8697431c2ba5⟩,
  ⟨0x7e07e0b557, 0x5c0a8177887f038000, 12309, 0x8697412c3ab5⟩,
  ⟨0x7e07e0b54f, 0x3c0a8177887f038000, 12309, 0x8697321c4ba5⟩,
]

private theorem ok070 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 11, 21]
      moves070 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node070 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 11, 21] :=
  nodeCovered_of_slice ok070

private def moves071 : List LeafMove := [
  ⟨0x7e07e0b4fc, 0xf0098177887f038000, 10035, 0x9786c1043ba25⟩,
  ⟨0x7e07e0b4f9, 0xe4098177887f038000, 7061, 0x9786143c5ba2⟩,
  ⟨0x7e07e0b4f5, 0xd4098177887f038000, 10173, 0x97860c41ba253⟩,
  ⟨0x7e07e0b4f3, 0xcc098177887f038000, 4494, 0x1970864c3a5b2⟩,
  ⟨0x7e07e0b4ed, 0xb4098177887f038000, 10173, 0x97860c31ab254⟩,
  ⟨0x7e07e0b4eb, 0xac098177887f038000, 4494, 0x1970863c4b5a2⟩,
  ⟨0x7e07e0b4e7, 0x9c098177887f038000, 10831, 0x869710cba4352⟩,
  ⟨0x7e07e0b4dd, 0x74098177887f038000, 12311, 0x8697143c2ba5⟩,
  ⟨0x7e07e0b4db, 0x6c098177887f038000, 10261, 0x97861043cba52⟩,
  ⟨0x7e07e0b4d7, 0x5c098177887f038000, 10012, 0x1086974c3a2b5⟩,
  ⟨0x7e07e0b4cf, 0x3c098177887f038000, 10012, 0x1086973c4b2a5⟩,
]

private theorem ok071 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 11, 19]
      moves071 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node071 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 11, 19] :=
  nodeCovered_of_slice ok071

private def moves072 : List LeafMove := [
  ⟨0x7e07e0b3f8, 0xe0078177887f038000, 7446, 0x86397b10a254c⟩,
  ⟨0x7e07e0b3f4, 0xd0078177887f038000, 10200, 0x97861032bc54a⟩,
  ⟨0x7e07e0b3f1, 0xc4078177887f038000, 9979, 0x97860b13a254c⟩,
  ⟨0x7e07e0b3dc, 0x70078177887f038000, 7066, 0x38697210b4ca5⟩,
  ⟨0x7e07e0b3d9, 0x64078177887f038000, 4496, 0x3086971b4c2a5⟩,
  ⟨0x7e07e0b3d5, 0x54078177887f038000, 12309, 0x8697321b4ca5⟩,
  ⟨0x7e07e0b3d3, 0x4c078177887f038000, 10012, 0x1086973b4c2a5⟩,
  ⟨0x7e07e0b3cd, 0x34078177887f038000, 9332, 0x97308621bca54⟩,
  ⟨0x7e07e0b3cb, 0x2c078177887f038000, 10853, 0x8697103bca254⟩,
  ⟨0x7e07e0b3c7, 0x1c078177887f038000, 4567, 0x97108632bca54⟩,
]

private theorem ok072 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 11, 15]
      moves072 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node072 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 11, 15] :=
  nodeCovered_of_slice ok072

private def moves073 : List LeafMove := [
  ⟨0x7e07e0b37c, 0xf0068177887f038000, 7610, 0x863972c0b54a1⟩,
  ⟨0x7e07e0b37a, 0xe8068177887f038000, 7610, 0x863971c0a54b2⟩,
  ⟨0x7e07e0b379, 0xe4068177887f038000, 10499, 0x978630cba2154⟩,
  ⟨0x7e07e0b376, 0xd8068177887f038000, 10171, 0x9786c0321ba54⟩,
  ⟨0x7e07e0b375, 0xd4068177887f038000, 10753, 0x86970c23ba541⟩,
  ⟨0x7e07e0b373, 0xcc068177887f038000, 10753, 0x86970c13ab542⟩,
  ⟨0x7e07e0b35e, 0x78068177887f038000, 7065, 0x38697021c4ba5⟩,
  ⟨0x7e07e0b35d, 0x74068177887f038000, 4497, 0x3086972c1a4b5⟩,
  ⟨0x7e07e0b35b, 0x6c068177887f038000, 4497, 0x3086971c2b4a5⟩,
  ⟨0x7e07e0b357, 0x5c068177887f038000, 12308, 0x8697321c4ba5⟩,
  ⟨0x7e07e0b34f, 0x3c068177887f038000, 9332, 0x97308621cba54⟩,
]

private theorem ok073 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 11, 13]
      moves073 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node073 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 11, 13] :=
  nodeCovered_of_slice ok073

private def moves074 : List LeafMove := [
  ⟨0x7e07e0b2fc, 0xf0058177887f038000, 7638, 0x8639710cba542⟩,
  ⟨0x7e07e0b2f9, 0xe4058177887f038000, 4466, 0x397861c54ba2⟩,
  ⟨0x7e07e0b2f5, 0xd4058177887f038000, 7271, 0x978613cba254⟩,
  ⟨0x7e07e0b2f3, 0xcc058177887f038000, 4500, 0x1097863c5ba42⟩,
  ⟨0x7e07e0b2dd, 0x74058177887f038000, 4467, 0x3086971c42ba5⟩,
  ⟨0x7e07e0b2db, 0x6c058177887f038000, 10840, 0x8697103cba425⟩,
  ⟨0x7e07e0b2d7, 0x5c058177887f038000, 9980, 0x1086973c42ba5⟩,
  ⟨0x7e07e0b2cf, 0x3c058177887f038000, 10853, 0x8697103cba254⟩,
]

private theorem ok074 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 11, 11]
      moves074 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node074 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 11, 11] :=
  nodeCovered_of_slice ok074

private def moves075 : List LeafMove := [
  ⟨0x7e07e0b1fc, 0xf0038177887f038000, 9693, 0x9786c1023ab54⟩,
  ⟨0x7e07e0b1f9, 0xe4038177887f038000, 10199, 0x97860c31ab542⟩,
  ⟨0x7e07e0b1f5, 0xd4038177887f038000, 10890, 0x860972c1b54a3⟩,
  ⟨0x7e07e0b1f3, 0xcc038177887f038000, 10852, 0x869710cba3254⟩,
  ⟨0x7e07e0b1dd, 0x74038177887f038000, 12313, 0x8697132c4ba5⟩,
  ⟨0x7e07e0b1db, 0x6c038177887f038000, 10040, 0x1086973cb24a5⟩,
  ⟨0x7e07e0b1d7, 0x5c038177887f038000, 10217, 0x108697c23a4b5⟩,
  ⟨0x7e07e0b1cf, 0x3c038177887f038000, 4567, 0x97108632cba54⟩,
]

private theorem ok075 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 11, 7]
      moves075 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node075 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 11, 7] :=
  nodeCovered_of_slice ok075

private def moves077 : List LeafMove := [
  ⟨0x7e07e07e78, 0xe01c80f7887f038000, 9984, 0x86975430ba21c⟩,
  ⟨0x7e07e07e5a, 0x681c80f7887f038000, 10264, 0x97861043b2a5c⟩,
  ⟨0x7e07e07e59, 0x641c80f7887f038000, 7446, 0x97086b43c521a⟩,
  ⟨0x7e07e07e4e, 0x381c80f7887f038000, 9693, 0x9786b2103ca54⟩,
  ⟨0x7e07e07e4b, 0x2c1c80f7887f038000, 10199, 0x97860b31ca542⟩,
  ⟨0x7e07e07e47, 0x1c1c80f7887f038000, 10921, 0x8609721bca543⟩,
]

private theorem ok077 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 7, 57]
      moves077 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node077 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 7, 57] :=
  nodeCovered_of_slice ok077

private def moves078 : List LeafMove := [
  ⟨0x7e07e07e39, 0xe41c00f7887f038000, 9984, 0x86975430ca21b⟩,
  ⟨0x7e07e07e1b, 0x6c1c00f7887f038000, 10294, 0x86974310c52ba⟩,
  ⟨0x7e07e07e0f, 0x3c1c00f7887f038000, 9984, 0x97862103cb54a⟩,
]

private theorem ok078 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 7, 56]
      moves078 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node078 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 7, 56] :=
  nodeCovered_of_slice ok078

end IndependentCoreHeavy0011
