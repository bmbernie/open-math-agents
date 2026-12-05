import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0011

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves006 : List LeafMove := [
  ⟨0x7e07e39e38, 0xe01c0737887f038000, 10908, 0x9786543acb021⟩,
  ⟨0x7e07e39e1a, 0x681c0737887f038000, 10217, 0x439786a51c0b2⟩,
  ⟨0x7e07e39e19, 0x641c0737887f038000, 4567, 0x86439705abc21⟩,
  ⟨0x7e07e39e0e, 0x381c0737887f038000, 10802, 0x97386a54b021c⟩,
  ⟨0x7e07e39e0b, 0x2c1c0737887f038000, 12310, 0x39786054a1cb2⟩,
  ⟨0x7e07e39e07, 0x1c1c0737887f038000, 9984, 0x86975430ac21b⟩,
]

private theorem ok006 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 57, 56]
      moves006 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node006 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 57, 56] :=
  nodeCovered_of_slice ok006

private def moves007 : List LeafMove := [
  ⟨0x7e07e396b8, 0xe00d0737887f038000, 10217, 0x439786a51b0c2⟩,
  ⟨0x7e07e396ac, 0xb00d0737887f038000, 10797, 0x97386a540cb21⟩,
  ⟨0x7e07e396aa, 0xa80d0737887f038000, 12308, 0x39786154a0cb2⟩,
  ⟨0x7e07e396a9, 0xa40d0737887f038000, 12309, 0x39786045a1bc2⟩,
  ⟨0x7e07e396a6, 0x980d0737887f038000, 10547, 0x86971435a2c0b⟩,
  ⟨0x7e07e396a5, 0x940d0737887f038000, 10015, 0x86974350a1b2c⟩,
  ⟨0x7e07e396a3, 0x8c0d0737887f038000, 10320, 0x978610543abc2⟩,
  ⟨0x7e07e3969c, 0x700d0737887f038000, 10831, 0x978643acb2105⟩,
  ⟨0x7e07e3969a, 0x680d0737887f038000, 9980, 0x4397861a05cb2⟩,
  ⟨0x7e07e39699, 0x640d0737887f038000, 10012, 0x4397860a1b5c2⟩,
  ⟨0x7e07e3968e, 0x380d0737887f038000, 10756, 0x97863a41bc052⟩,
  ⟨0x7e07e3968d, 0x340d0737887f038000, 9931, 0x86973a40cb512⟩,
  ⟨0x7e07e3968b, 0x2c0d0737887f038000, 12305, 0x39786104a5bc2⟩,
  ⟨0x7e07e39687, 0x1c0d0737887f038000, 10264, 0x97861043a2c5b⟩,
]

private theorem ok007 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 57, 26]
      moves007 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node007 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 57, 26] :=
  nodeCovered_of_slice ok007

private def moves008 : List LeafMove := [
  ⟨0x7e07e39678, 0xe00c8737887f038000, 4567, 0x86439705acb21⟩,
  ⟨0x7e07e3966a, 0xa80c8737887f038000, 12309, 0x39786054a1cb2⟩,
  ⟨0x7e07e39669, 0xa40c8737887f038000, 9332, 0x86039754acb21⟩,
  ⟨0x7e07e39666, 0x980c8737887f038000, 10200, 0x86974305ac21b⟩,
  ⟨0x7e07e39663, 0x8c0c8737887f038000, 7066, 0x9786543a1cb2⟩,
  ⟨0x7e07e3965a, 0x680c8737887f038000, 10012, 0x4397860a1c5b2⟩,
  ⟨0x7e07e39659, 0x640c8737887f038000, 10853, 0x9786430acb521⟩,
  ⟨0x7e07e3964e, 0x380c8737887f038000, 9979, 0x86973a40b521c⟩,
  ⟨0x7e07e3964b, 0x2c0c8737887f038000, 4496, 0x397864a1c5b2⟩,
  ⟨0x7e07e39647, 0x1c0c8737887f038000, 7446, 0x97086a43b521c⟩,
]

private theorem ok008 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 57, 25]
      moves008 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node008 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 57, 25] :=
  nodeCovered_of_slice ok008

private def moves009 : List LeafMove := [
  ⟨0x7e07e393b8, 0xe0070737887f038000, 10802, 0x97386a54c021b⟩,
  ⟨0x7e07e393b2, 0xc8070737887f038000, 10547, 0x86971543a2b0c⟩,
  ⟨0x7e07e393b1, 0xc4070737887f038000, 10200, 0x86975403ab21c⟩,
  ⟨0x7e07e3939a, 0x68070737887f038000, 10756, 0x97863a41cb052⟩,
  ⟨0x7e07e39399, 0x64070737887f038000, 9979, 0x86973a40c521b⟩,
  ⟨0x7e07e39396, 0x58070737887f038000, 10035, 0x9786a2143cb05⟩,
  ⟨0x7e07e39393, 0x4c070737887f038000, 10263, 0x97861043a2b5c⟩,
  ⟨0x7e07e3938e, 0x38070737887f038000, 7638, 0x8639721acb540⟩,
  ⟨0x7e07e3938b, 0x2c070737887f038000, 7610, 0x863970a1c54b2⟩,
  ⟨0x7e07e39387, 0x1c070737887f038000, 9693, 0x9786a2103bc54⟩,
]

private theorem ok009 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 57, 14]
      moves009 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node009 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 57, 14] :=
  nodeCovered_of_slice ok009

private def moves010 : List LeafMove := [
  ⟨0x7e07e392f8, 0xe0058737887f038000, 12310, 0x39786054a1bc2⟩,
  ⟨0x7e07e392f4, 0xd0058737887f038000, 10015, 0x86975430a2c1b⟩,
  ⟨0x7e07e392f2, 0xc8058737887f038000, 10320, 0x978610354acb2⟩,
  ⟨0x7e07e392f1, 0xc4058737887f038000, 7066, 0x9786354a1bc2⟩,
  ⟨0x7e07e392dc, 0x70058737887f038000, 9931, 0x86973a40bc521⟩,
  ⟨0x7e07e392da, 0x68058737887f038000, 12305, 0x39786104a5cb2⟩,
  ⟨0x7e07e392d9, 0x64058737887f038000, 4496, 0x397864a1b5c2⟩,
  ⟨0x7e07e392d6, 0x58058737887f038000, 10263, 0x97861034a2c5b⟩,
  ⟨0x7e07e392d5, 0x54058737887f038000, 7459, 0x97086a435cb21⟩,
  ⟨0x7e07e392d3, 0x4c058737887f038000, 7061, 0x9786143a5cb2⟩,
  ⟨0x7e07e392ce, 0x38058737887f038000, 7610, 0x863970a1b54c2⟩,
  ⟨0x7e07e392cd, 0x34058737887f038000, 10499, 0x978630acb2154⟩,
  ⟨0x7e07e392cb, 0x2c058737887f038000, 4466, 0x397861a54cb2⟩,
  ⟨0x7e07e392c7, 0x1c058737887f038000, 10199, 0x97860a31bc542⟩,
]

private theorem ok010 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 57, 11]
      moves010 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node010 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 57, 11] :=
  nodeCovered_of_slice ok010

private def moves011 : List LeafMove := [
  ⟨0x7e07e391f8, 0xe0038737887f038000, 9984, 0x86975430ab21c⟩,
  ⟨0x7e07e391da, 0x68038737887f038000, 10264, 0x97861043a2b5c⟩,
  ⟨0x7e07e391d9, 0x64038737887f038000, 7446, 0x97086a43c521b⟩,
  ⟨0x7e07e391ce, 0x38038737887f038000, 9693, 0x9786a2103cb54⟩,
  ⟨0x7e07e391cb, 0x2c038737887f038000, 10199, 0x97860a31cb542⟩,
  ⟨0x7e07e391c7, 0x1c038737887f038000, 10921, 0x8609721acb543⟩,
]

private theorem ok011 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 57, 7]
      moves011 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node011 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 57, 7] :=
  nodeCovered_of_slice ok011

private def moves013 : List LeafMove := [
  ⟨0x7e07e38e78, 0xe01c8717887f038000, 10908, 0x9786543bca021⟩,
  ⟨0x7e07e38e5a, 0x681c8717887f038000, 10217, 0x439786b51c0a2⟩,
  ⟨0x7e07e38e59, 0x641c8717887f038000, 4567, 0x86439705bac21⟩,
  ⟨0x7e07e38e4e, 0x381c8717887f038000, 10802, 0x97386b54a021c⟩,
  ⟨0x7e07e38e4b, 0x2c1c8717887f038000, 12310, 0x39786054b1ca2⟩,
  ⟨0x7e07e38e47, 0x1c1c8717887f038000, 9984, 0x86975430bc21a⟩,
]

private theorem ok013 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 56, 57]
      moves013 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node013 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 56, 57] :=
  nodeCovered_of_slice ok013

private def moves014 : List LeafMove := [
  ⟨0x7e07e38e39, 0xe41c0717887f038000, 10908, 0x9786543cba021⟩,
  ⟨0x7e07e38e1b, 0x6c1c0717887f038000, 10201, 0x439786c510ba2⟩,
  ⟨0x7e07e38e0f, 0x3c1c0717887f038000, 10921, 0x9738654cba210⟩,
]

private theorem ok014 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 56, 56]
      moves014 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node014 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 56, 56] :=
  nodeCovered_of_slice ok014

private def moves015 : List LeafMove := [
  ⟨0x7e07e386f8, 0xe00d8717887f038000, 10201, 0x439786b510ca2⟩,
  ⟨0x7e07e386ec, 0xb00d8717887f038000, 10890, 0x973864b5a10c2⟩,
  ⟨0x7e07e386e9, 0xa40d8717887f038000, 12313, 0x39786504b1ac2⟩,
  ⟨0x7e07e386e5, 0x940d8717887f038000, 9852, 0x8697543b02c1a⟩,
  ⟨0x7e07e386e3, 0x8c0d8717887f038000, 10713, 0x978651043bca2⟩,
  ⟨0x7e07e386dc, 0x700d8717887f038000, 10852, 0x978643bac2510⟩,
  ⟨0x7e07e386d9, 0x640d8717887f038000, 10040, 0x4397860ba51c2⟩,
  ⟨0x7e07e386cd, 0x340d8717887f038000, 10665, 0x97863b04ac125⟩,
  ⟨0x7e07e386cb, 0x2c0d8717887f038000, 12306, 0x39786104b5ac2⟩,
  ⟨0x7e07e386c7, 0x1c0d8717887f038000, 10294, 0x97861043b25ca⟩,
]

private theorem ok015 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 56, 27]
      moves015 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node015 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 56, 27] :=
  nodeCovered_of_slice ok015

private def moves016 : List LeafMove := [
  ⟨0x7e07e3867a, 0xe80c8717887f038000, 10217, 0x439786c50b1a2⟩,
  ⟨0x7e07e38679, 0xe40c8717887f038000, 4567, 0x86439705cab21⟩,
  ⟨0x7e07e3866e, 0xb80c8717887f038000, 10890, 0x973865c4a21b0⟩,
  ⟨0x7e07e3866b, 0xac0c8717887f038000, 12313, 0x39786405c1ab2⟩,
  ⟨0x7e07e38667, 0x9c0c8717887f038000, 9693, 0x8697c4350ba21⟩,
  ⟨0x7e07e3865e, 0x780c8717887f038000, 10852, 0x978643cab0521⟩,
  ⟨0x7e07e3865b, 0x6c0c8717887f038000, 10040, 0x4397860ca51b2⟩,
  ⟨0x7e07e3864f, 0x3c0c8717887f038000, 10199, 0x86973c04ba215⟩,
]

private theorem ok016 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 56, 25]
      moves016 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node016 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 56, 25] :=
  nodeCovered_of_slice ok016

end IndependentCoreHeavy0011
