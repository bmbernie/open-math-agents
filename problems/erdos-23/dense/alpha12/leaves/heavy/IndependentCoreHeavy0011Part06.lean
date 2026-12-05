import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0011

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves058 : List LeafMove := [
  ⟨0x7e07e0bf38, 0xe01e0177887f038000, 10802, 0x97386b54c210a⟩,
  ⟨0x7e07e0bf34, 0xd01e0177887f038000, 10200, 0x86975423ba10c⟩,
  ⟨0x7e07e0bf31, 0xc41e0177887f038000, 10547, 0x86970543b1a2c⟩,
  ⟨0x7e07e0bf1c, 0x701e0177887f038000, 9979, 0x86973b42c510a⟩,
  ⟨0x7e07e0bf19, 0x641e0177887f038000, 10756, 0x97863b40ca251⟩,
  ⟨0x7e07e0bf15, 0x541e0177887f038000, 10263, 0x97860243b1a5c⟩,
  ⟨0x7e07e0bf13, 0x4c1e0177887f038000, 10035, 0x9786b1043ca25⟩,
  ⟨0x7e07e0bf0d, 0x341e0177887f038000, 7610, 0x863972b0c54a1⟩,
  ⟨0x7e07e0bf0b, 0x2c1e0177887f038000, 7638, 0x8639710bca542⟩,
  ⟨0x7e07e0bf07, 0x1c1e0177887f038000, 9693, 0x9786b1023ac54⟩,
]

private theorem ok058 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 11, 60]
      moves058 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node058 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 11, 60] :=
  nodeCovered_of_slice ok058

private def moves059 : List LeafMove := [
  ⟨0x7e07e0be78, 0xe01c8177887f038000, 12310, 0x39786054b1ac2⟩,
  ⟨0x7e07e0be74, 0xd01c8177887f038000, 10015, 0x86975430b2c1a⟩,
  ⟨0x7e07e0be72, 0xc81c8177887f038000, 10320, 0x978610354bca2⟩,
  ⟨0x7e07e0be71, 0xc41c8177887f038000, 7066, 0x9786354b1ac2⟩,
  ⟨0x7e07e0be5c, 0x701c8177887f038000, 9931, 0x86973b40ac521⟩,
  ⟨0x7e07e0be5a, 0x681c8177887f038000, 12305, 0x39786104b5ca2⟩,
  ⟨0x7e07e0be59, 0x641c8177887f038000, 4496, 0x397864b1a5c2⟩,
  ⟨0x7e07e0be56, 0x581c8177887f038000, 10263, 0x97861034b2c5a⟩,
  ⟨0x7e07e0be55, 0x541c8177887f038000, 7459, 0x97086b435ca21⟩,
  ⟨0x7e07e0be53, 0x4c1c8177887f038000, 7061, 0x9786143b5ca2⟩,
  ⟨0x7e07e0be4e, 0x381c8177887f038000, 7610, 0x863970b1a54c2⟩,
  ⟨0x7e07e0be4d, 0x341c8177887f038000, 10499, 0x978630bca2154⟩,
  ⟨0x7e07e0be4b, 0x2c1c8177887f038000, 4466, 0x397861b54ca2⟩,
  ⟨0x7e07e0be47, 0x1c1c8177887f038000, 10199, 0x97860b31ac542⟩,
]

private theorem ok059 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 11, 57]
      moves059 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node059 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 11, 57] :=
  nodeCovered_of_slice ok059

private def moves060 : List LeafMove := [
  ⟨0x7e07e0be3c, 0xf01c0177887f038000, 10802, 0x97386c54b210a⟩,
  ⟨0x7e07e0be39, 0xe41c0177887f038000, 12310, 0x39786054c1ab2⟩,
  ⟨0x7e07e0be35, 0xd41c0177887f038000, 9852, 0x8697354c01a2b⟩,
  ⟨0x7e07e0be33, 0xcc1c0177887f038000, 10713, 0x978631054cab2⟩,
  ⟨0x7e07e0be1d, 0x741c0177887f038000, 10665, 0x97863c04ba215⟩,
  ⟨0x7e07e0be1b, 0x6c1c0177887f038000, 12306, 0x39786104c5ba2⟩,
  ⟨0x7e07e0be17, 0x5c1c0177887f038000, 10264, 0x86973410c5b2a⟩,
  ⟨0x7e07e0be0f, 0x3c1c0177887f038000, 7446, 0x86397c10a254b⟩,
]

private theorem ok060 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 11, 56]
      moves060 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node060 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 11, 56] :=
  nodeCovered_of_slice ok060

private def moves061 : List LeafMove := [
  ⟨0x7e07e0bd78, 0xe01a8177887f038000, 9852, 0x8697354b01a2c⟩,
  ⟨0x7e07e0bd74, 0xd01a8177887f038000, 10461, 0x97862540ba13c⟩,
  ⟨0x7e07e0bd72, 0xc81a8177887f038000, 10310, 0x97861054b3a2c⟩,
  ⟨0x7e07e0bd71, 0xc41a8177887f038000, 7410, 0x97086b54c213a⟩,
  ⟨0x7e07e0bd5c, 0x701a8177887f038000, 10309, 0x86973420b1a5c⟩,
  ⟨0x7e07e0bd5a, 0x681a8177887f038000, 12723, 0x8976b3140ac52⟩,
  ⟨0x7e07e0bd59, 0x641a8177887f038000, 7616, 0x970864b3c25a1⟩,
  ⟨0x7e07e0bd56, 0x581a8177887f038000, 9853, 0x9786120b43a5c⟩,
  ⟨0x7e07e0bd55, 0x541a8177887f038000, 10011, 0x97860b24c513a⟩,
  ⟨0x7e07e0bd53, 0x4c1a8177887f038000, 10173, 0x97860b41ca253⟩,
  ⟨0x7e07e0bd4e, 0x381a8177887f038000, 10171, 0x9786b1320ca54⟩,
  ⟨0x7e07e0bd4d, 0x341a8177887f038000, 10753, 0x86970b23ca541⟩,
  ⟨0x7e07e0bd4b, 0x2c1a8177887f038000, 7271, 0x978613bca254⟩,
  ⟨0x7e07e0bd47, 0x1c1a8177887f038000, 10890, 0x860972b1c54a3⟩,
]

private theorem ok061 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 11, 53]
      moves061 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node061 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 11, 53] :=
  nodeCovered_of_slice ok061

private def moves062 : List LeafMove := [
  ⟨0x7e07e0bd3c, 0xf01a0177887f038000, 10200, 0x86975423ca10b⟩,
  ⟨0x7e07e0bd39, 0xe41a0177887f038000, 10015, 0x86975430c2b1a⟩,
  ⟨0x7e07e0bd35, 0xd41a0177887f038000, 10461, 0x97862540ca13b⟩,
  ⟨0x7e07e0bd33, 0xcc1a0177887f038000, 10854, 0x97865410c23ba⟩,
  ⟨0x7e07e0bd1d, 0x741a0177887f038000, 10766, 0x86972403c51ba⟩,
  ⟨0x7e07e0bd1b, 0x6c1a0177887f038000, 10461, 0x86973104cb52a⟩,
  ⟨0x7e07e0bd17, 0x5c1a0177887f038000, 10015, 0x97861024c3a5b⟩,
  ⟨0x7e07e0bd0f, 0x3c1a0177887f038000, 10200, 0x97861032cb54a⟩,
]

private theorem ok062 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 11, 52]
      moves062 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node062 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 11, 52] :=
  nodeCovered_of_slice ok062

private def moves063 : List LeafMove := [
  ⟨0x7e07e0bcf8, 0xe0198177887f038000, 10713, 0x978631054bac2⟩,
  ⟨0x7e07e0bcf4, 0xd0198177887f038000, 10854, 0x97865410b23ca⟩,
  ⟨0x7e07e0bcf1, 0xc4198177887f038000, 7063, 0x9786154b3ac2⟩,
  ⟨0x7e07e0bcdc, 0x70198177887f038000, 10310, 0x86973410b2c5a⟩,
  ⟨0x7e07e0bcd9, 0x64198177887f038000, 7064, 0x9786314b5ca2⟩,
  ⟨0x7e07e0bcd5, 0x54198177887f038000, 10666, 0x86970b41ac532⟩,
  ⟨0x7e07e0bcd3, 0x4c198177887f038000, 4494, 0x1970864b3a5c2⟩,
  ⟨0x7e07e0bccd, 0x34198177887f038000, 10753, 0x86970b13ac542⟩,
  ⟨0x7e07e0bccb, 0x2c198177887f038000, 4500, 0x1097863b5ca42⟩,
  ⟨0x7e07e0bcc7, 0x1c198177887f038000, 10852, 0x869710bca3254⟩,
]

private theorem ok063 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 11, 51]
      moves063 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node063 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 11, 51] :=
  nodeCovered_of_slice ok063

private def moves064 : List LeafMove := [
  ⟨0x7e07e0bc7c, 0xf0188177887f038000, 10547, 0x86970543c1a2b⟩,
  ⟨0x7e07e0bc7a, 0xe8188177887f038000, 10320, 0x978601354cba2⟩,
  ⟨0x7e07e0bc79, 0xe4188177887f038000, 7066, 0x9786354c1ab2⟩,
  ⟨0x7e07e0bc76, 0xd8188177887f038000, 10310, 0x97860154c3a2b⟩,
  ⟨0x7e07e0bc75, 0xd4188177887f038000, 7410, 0x97086c54b213a⟩,
  ⟨0x7e07e0bc73, 0xcc188177887f038000, 7063, 0x9786154c3ab2⟩,
  ⟨0x7e07e0bc5e, 0x78188177887f038000, 10309, 0x97860134c5b2a⟩,
  ⟨0x7e07e0bc5d, 0x74188177887f038000, 7406, 0x97086c342ba15⟩,
  ⟨0x7e07e0bc5b, 0x6c188177887f038000, 7062, 0x9786143c5ba2⟩,
  ⟨0x7e07e0bc57, 0x5c188177887f038000, 9931, 0x97860c14ba235⟩,
  ⟨0x7e07e0bc4f, 0x3c188177887f038000, 9979, 0x97860c13a254b⟩,
]

private theorem ok064 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 11, 49]
      moves064 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node064 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 11, 49] :=
  nodeCovered_of_slice ok064

end IndependentCoreHeavy0011
