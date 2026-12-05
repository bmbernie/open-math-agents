import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0004

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves113 : List LeafMove := [
  ⟨0x7e07e0b4fd, 0xf4098167887f038000, 11418, 0xc0761943825ba⟩,
]

private theorem ok113 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 11, 19]
      moves113 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node113 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 11, 19] :=
  nodeCovered_of_slice ok113

private def moves114 : List LeafMove := [
  ⟨0x7e07e0b3fc, 0xf0078167887f038000, 12266, 0x736c910b28a54⟩,
  ⟨0x7e07e0b3f9, 0xe4078167887f038000, 9683, 0x70369c1b82a54⟩,
  ⟨0x7e07e0b3f5, 0xd4078167887f038000, 8463, 0x7069c132b8a54⟩,
  ⟨0x7e07e0b3f3, 0xcc078167887f038000, 5865, 0x7106c9b83a254⟩,
]

private theorem ok114 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 11, 15]
      moves114 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node114 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 11, 15] :=
  nodeCovered_of_slice ok114

private def moves115 : List LeafMove := [
  ⟨0x7e07e0b37e, 0xf8068167887f038000, 11388, 0xc37690218ba54⟩,
  ⟨0x7e07e0b377, 0xdc068167887f038000, 8556, 0xc70693218ba54⟩,
]

private theorem ok115 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 11, 13]
      moves115 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node115 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 11, 13] :=
  nodeCovered_of_slice ok115

private def moves116 : List LeafMove := [
]

private theorem ok116 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 11, 11]
      moves116 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node116 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 11, 11] :=
  nodeCovered_of_slice ok116

private def moves117 : List LeafMove := [
  ⟨0x7e07e0b1fd, 0xf4038167887f038000, 8555, 0xc70691328ba54⟩,
]

private theorem ok117 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 11, 7]
      moves117 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node117 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 11, 7] :=
  nodeCovered_of_slice ok117

private def moves119 : List LeafMove := [
  ⟨0x7e07e07ef8, 0xe01d80e7887f038000, 8273, 0x6b78543109a2c⟩,
  ⟨0x7e07e07edc, 0x701d80e7887f038000, 4793, 0xb7621043985ac⟩,
  ⟨0x7e07e07ed9, 0x641d80e7887f038000, 9774, 0x7b6914382a5c⟩,
  ⟨0x7e07e07ecd, 0x341d80e7887f038000, 8555, 0xb70692318ac54⟩,
]

private theorem ok119 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 7, 59]
      moves119 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node119 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 7, 59] :=
  nodeCovered_of_slice ok119

private def moves120 : List LeafMove := [
  ⟨0x7e07e07e7a, 0xe81c80e7887f038000, 12133, 0x67810cb5439a2⟩,
  ⟨0x7e07e07e79, 0xe41c80e7887f038000, 12274, 0x6078cb5439a21⟩,
  ⟨0x7e07e07e5e, 0x781c80e7887f038000, 11024, 0x769b021c843a5⟩,
  ⟨0x7e07e07e5b, 0x6c1c80e7887f038000, 11904, 0x67189bc432a5⟩,
  ⟨0x7e07e07e4f, 0x3c1c80e7887f038000, 7974, 0x706b921c83a54⟩,
]

private theorem ok120 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 7, 57]
      moves120 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node120 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 7, 57] :=
  nodeCovered_of_slice ok120

private def moves121 : List LeafMove := [
  ⟨0x7e07e07e3b, 0xec1c00e7887f038000, 8273, 0x6c78543109a2b⟩,
  ⟨0x7e07e07e1f, 0x7c1c00e7887f038000, 8273, 0x7c69210438b5a⟩,
]

private theorem ok121 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 7, 56]
      moves121 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node121 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 7, 56] :=
  nodeCovered_of_slice ok121

private def moves122 : List LeafMove := [
  ⟨0x7e07e077f8, 0xe00f80e7887f038000, 8273, 0x7b69210438c5a⟩,
  ⟨0x7e07e077e9, 0xa40f80e7887f038000, 5945, 0x70b692138c5a4⟩,
]

private theorem ok122 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 7, 31]
      moves122 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node122 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 7, 31] :=
  nodeCovered_of_slice ok122

private def moves123 : List LeafMove := [
  ⟨0x7e07e076fc, 0xf00d80e7887f038000, 11024, 0x769c210b843a5⟩,
  ⟨0x7e07e076f9, 0xe40d80e7887f038000, 11904, 0x67189cb432a5⟩,
  ⟨0x7e07e076ed, 0xb40d80e7887f038000, 7961, 0x7069cb2138a54⟩,
  ⟨0x7e07e076eb, 0xac0d80e7887f038000, 5852, 0x71069cb83a254⟩,
  ⟨0x7e07e076e7, 0x9c0d80e7887f038000, 5411, 0x71069bc28a435⟩,
  ⟨0x7e07e076dd, 0x740d80e7887f038000, 12383, 0x6708cb43921a5⟩,
]

private theorem ok123 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 7, 27]
      moves123 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node123 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 7, 27] :=
  nodeCovered_of_slice ok123

private def moves124 : List LeafMove := [
  ⟨0x7e07e0767e, 0xf80c80e7887f038000, 4793, 0xc7602143985ab⟩,
  ⟨0x7e07e0767b, 0xec0c80e7887f038000, 9774, 0x7c6914382a5b⟩,
  ⟨0x7e07e0766f, 0xbc0c80e7887f038000, 5945, 0x70c692138b4a5⟩,
]

private theorem ok124 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 7, 25]
      moves124 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node124 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 7, 25] :=
  nodeCovered_of_slice ok124

private def moves125 : List LeafMove := [
  ⟨0x7e07e073f9, 0xe40780e7887f038000, 7974, 0x706c921b83a54⟩,
  ⟨0x7e07e073f3, 0xcc0780e7887f038000, 5411, 0x71069cb28a543⟩,
]

private theorem ok125 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 7, 15]
      moves125 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node125 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 7, 15] :=
  nodeCovered_of_slice ok125

private def moves126 : List LeafMove := [
  ⟨0x7e07e072fd, 0xf40580e7887f038000, 8555, 0xc70691328ab54⟩,
]

private theorem ok126 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 7, 11]
      moves126 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node126 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 7, 11] :=
  nodeCovered_of_slice ok126

private def moves127 : List LeafMove := [
]

private theorem ok127 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 7, 7]
      moves127 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node127 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 7, 7] :=
  nodeCovered_of_slice ok127

end IndependentCoreHeavy0004
