import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0004

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves054 : List LeafMove := [
  ⟨0x7e07e1b6ec, 0xb00d8367887f038000, 11903, 0x67389410bac52⟩,
  ⟨0x7e07e1b6e5, 0x940d8367887f038000, 11903, 0x76098143bac25⟩,
]

private theorem ok054 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 27, 27]
      moves054 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node054 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 27, 27] :=
  nodeCovered_of_slice ok054

private def moves055 : List LeafMove := [
  ⟨0x7e07e1b67c, 0xf00c8367887f038000, 5866, 0x6437c8a90b521⟩,
  ⟨0x7e07e1b66e, 0xb80c8367887f038000, 11669, 0x673c8940a1b52⟩,
  ⟨0x7e07e1b66d, 0xb40c8367887f038000, 9684, 0x63078c4a95b12⟩,
  ⟨0x7e07e1b667, 0x9c0c8367887f038000, 11761, 0x760c9843a1b25⟩,
]

private theorem ok055 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 27, 25]
      moves055 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node055 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 27, 25] :=
  nodeCovered_of_slice ok055

private def moves056 : List LeafMove := [
  ⟨0x7e07e1b3f8, 0xe0078367887f038000, 11904, 0x376498ba105c2⟩,
  ⟨0x7e07e1b3f4, 0xd0078367887f038000, 11852, 0x76924ba1083c5⟩,
  ⟨0x7e07e1b3f1, 0xc4078367887f038000, 9304, 0x70694b8a13c52⟩,
  ⟨0x7e07e1b3ec, 0xb0078367887f038000, 12270, 0x7369a2b108c54⟩,
  ⟨0x7e07e1b3e9, 0xa4078367887f038000, 9962, 0x70369ab81c524⟩,
  ⟨0x7e07e1b3e5, 0x94078367887f038000, 7958, 0x7069a2b183c54⟩,
  ⟨0x7e07e1b3e3, 0x8c078367887f038000, 5936, 0x71069ab83c524⟩,
  ⟨0x7e07e1b3dc, 0x70078367887f038000, 11450, 0x6738ba91042c5⟩,
  ⟨0x7e07e1b3d5, 0x54078367887f038000, 11354, 0x760ab981324c5⟩,
]

private theorem ok056 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 27, 15]
      moves056 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node056 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 27, 15] :=
  nodeCovered_of_slice ok056

private def moves057 : List LeafMove := [
  ⟨0x7e07e1b37c, 0xf0068367887f038000, 9365, 0x637802ca94b15⟩,
  ⟨0x7e07e1b37a, 0xe8068367887f038000, 9304, 0x63780c9a41b25⟩,
  ⟨0x7e07e1b379, 0xe4068367887f038000, 9962, 0x63078ac94b251⟩,
  ⟨0x7e07e1b376, 0xd8068367887f038000, 11336, 0x76c02931a84b5⟩,
  ⟨0x7e07e1b375, 0xd4068367887f038000, 12934, 0x607823ca94b15⟩,
  ⟨0x7e07e1b373, 0xcc068367887f038000, 12714, 0x60783c9a41b25⟩,
  ⟨0x7e07e1b36e, 0xb8068367887f038000, 12256, 0x736920ca18b54⟩,
  ⟨0x7e07e1b36d, 0xb4068367887f038000, 9684, 0x70369a2c81b54⟩,
  ⟨0x7e07e1b36b, 0xac068367887f038000, 9925, 0x70369ca812b54⟩,
  ⟨0x7e07e1b367, 0x9c068367887f038000, 8086, 0x70692ca318b54⟩,
  ⟨0x7e07e1b35e, 0x78068367887f038000, 11277, 0x6738ca41920b5⟩,
  ⟨0x7e07e1b357, 0x5c068367887f038000, 11354, 0x760ac981423b5⟩,
]

private theorem ok057 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 27, 13]
      moves057 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node057 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 27, 13] :=
  nodeCovered_of_slice ok057

private def moves058 : List LeafMove := [
  ⟨0x7e07e1b2fc, 0xf0058367887f038000, 11761, 0x673c8910a4b52⟩,
  ⟨0x7e07e1b2f5, 0xd4058367887f038000, 11669, 0x760c9813a4b25⟩,
  ⟨0x7e07e1b2ed, 0xb4058367887f038000, 9684, 0x70369c1a82b45⟩,
  ⟨0x7e07e1b2e7, 0x9c058367887f038000, 5866, 0x7106c9a83b254⟩,
]

private theorem ok058 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 27, 11]
      moves058 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node058 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 27, 11] :=
  nodeCovered_of_slice ok058

private def moves059 : List LeafMove := [
  ⟨0x7e07e1b1fc, 0xf0038367887f038000, 11024, 0x769c210a843b5⟩,
  ⟨0x7e07e1b1f9, 0xe4038367887f038000, 11904, 0x67189ca432b5⟩,
  ⟨0x7e07e1b1ed, 0xb4038367887f038000, 7961, 0x7069ca2138b54⟩,
  ⟨0x7e07e1b1eb, 0xac038367887f038000, 5852, 0x71069ca83b254⟩,
  ⟨0x7e07e1b1e7, 0x9c038367887f038000, 5411, 0x71069ac28b435⟩,
  ⟨0x7e07e1b1dd, 0x74038367887f038000, 12383, 0x6708ca43921b5⟩,
]

private theorem ok059 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 27, 7]
      moves059 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node059 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 27, 7] :=
  nodeCovered_of_slice ok059

private def moves061 : List LeafMove := [
  ⟨0x7e07e19faa, 0xa81f0327887f038000, 5946, 0x63b784519a0c2⟩,
  ⟨0x7e07e19fa9, 0xa41f0327887f038000, 8556, 0xb63780549ca21⟩,
  ⟨0x7e07e19fa6, 0x981f0327887f038000, 8275, 0x6b78435219a0c⟩,
  ⟨0x7e07e19fa3, 0x8c1f0327887f038000, 4794, 0xb6701543892ac⟩,
  ⟨0x7e07e19f8e, 0x381f0327887f038000, 9776, 0x36b7842190a5c⟩,
  ⟨0x7e07e19f8b, 0x2c1f0327887f038000, 11422, 0xb3760914825ca⟩,
  ⟨0x7e07e19f87, 0x1c1f0327887f038000, 4793, 0xb7602143985ca⟩,
]

private theorem ok061 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 25, 62]
      moves061 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node061 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 25, 62] :=
  nodeCovered_of_slice ok061

private def moves062 : List LeafMove := [
  ⟨0x7e07e19eec, 0xb01d8327887f038000, 5946, 0x63b785409c2a1⟩,
  ⟨0x7e07e19ee6, 0x981d8327887f038000, 8274, 0x6b78543109c2a⟩,
  ⟨0x7e07e19ee5, 0x941d8327887f038000, 12019, 0x60b784359c2a1⟩,
  ⟨0x7e07e19ece, 0x381d8327887f038000, 9775, 0x36b7840192c5a⟩,
  ⟨0x7e07e19ec7, 0x1c1d8327887f038000, 9774, 0x7b6914382c5a⟩,
]

private theorem ok062 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 25, 59]
      moves062 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node062 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 25, 59] :=
  nodeCovered_of_slice ok062

private def moves063 : List LeafMove := [
  ⟨0x7e07e19ebc, 0xf01d0327887f038000, 5412, 0x64378cb59a021⟩,
  ⟨0x7e07e19eae, 0xb81d0327887f038000, 7958, 0x6378c4b591a02⟩,
  ⟨0x7e07e19ead, 0xb41d0327887f038000, 8086, 0x63784bc059a12⟩,
  ⟨0x7e07e19eab, 0xac1d0327887f038000, 11354, 0x673cb895140a2⟩,
  ⟨0x7e07e19ea7, 0x9c1d0327887f038000, 11339, 0x6743c80b591a2⟩,
  ⟨0x7e07e19e9e, 0x781d0327887f038000, 5936, 0x64378cb91a052⟩,
  ⟨0x7e07e19e9d, 0x741d0327887f038000, 5866, 0x6437b8c90a512⟩,
  ⟨0x7e07e19e8f, 0x3c1d0327887f038000, 12935, 0x736940bc81a52⟩,
]

private theorem ok063 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 25, 58]
      moves063 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node063 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 25, 58] :=
  nodeCovered_of_slice ok063

private def moves064 : List LeafMove := [
  ⟨0x7e07e19e6e, 0xb81c8327887f038000, 8463, 0x6378c405b9a21⟩,
  ⟨0x7e07e19e67, 0x9c1c8327887f038000, 12266, 0x607c843b59a21⟩,
  ⟨0x7e07e19e5e, 0x781c8327887f038000, 5865, 0x6437c8b90a521⟩,
  ⟨0x7e07e19e4f, 0x3c1c8327887f038000, 9683, 0x63078c4b95a21⟩,
]

private theorem ok064 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 25, 57]
      moves064 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node064 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 25, 57] :=
  nodeCovered_of_slice ok064

end IndependentCoreHeavy0004
