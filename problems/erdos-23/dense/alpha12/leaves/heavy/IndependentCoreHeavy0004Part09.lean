import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0004

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves105 : List LeafMove := [
  ⟨0x7e07e0bc7e, 0xf8188167887f038000, 4794, 0xc6701354892ba⟩,
  ⟨0x7e07e0bc7d, 0xf4188167887f038000, 12019, 0x60c785439a1b2⟩,
  ⟨0x7e07e0bc77, 0xdc188167887f038000, 9776, 0x7c6915483a2b⟩,
  ⟨0x7e07e0bc5f, 0x7c188167887f038000, 9775, 0x7c6913485b2a⟩,
]

private theorem ok105 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 11, 49]
      moves105 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node105 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 11, 49] :=
  nodeCovered_of_slice ok105

private def moves106 : List LeafMove := [
  ⟨0x7e07e0b7f8, 0xe00f8167887f038000, 9774, 0x36b7841095c2a⟩,
  ⟨0x7e07e0b7f4, 0xd00f8167887f038000, 8274, 0x7b69210438c5a⟩,
  ⟨0x7e07e0b7f1, 0xc40f8167887f038000, 9775, 0x7b6913485c2a⟩,
  ⟨0x7e07e0b7ec, 0xb00f8167887f038000, 12019, 0x73b691028c5a4⟩,
  ⟨0x7e07e0b7e5, 0x940f8167887f038000, 5946, 0x70b692138c5a4⟩,
]

private theorem ok106 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 11, 31]
      moves106 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node106 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 11, 31] :=
  nodeCovered_of_slice ok106

private def moves107 : List LeafMove := [
  ⟨0x7e07e0b77c, 0xf00e8167887f038000, 9304, 0x63780c9b42a15⟩,
  ⟨0x7e07e0b77a, 0xe80e8167887f038000, 9365, 0x637801cb94a25⟩,
  ⟨0x7e07e0b779, 0xe40e8167887f038000, 9962, 0x63078bc94a152⟩,
  ⟨0x7e07e0b776, 0xd80e8167887f038000, 11336, 0x76c01932b84a5⟩,
  ⟨0x7e07e0b775, 0xd40e8167887f038000, 12714, 0x60783c9b42a15⟩,
  ⟨0x7e07e0b773, 0xcc0e8167887f038000, 12934, 0x607813cb94a25⟩,
  ⟨0x7e07e0b76e, 0xb80e8167887f038000, 12256, 0x736910cb28a54⟩,
  ⟨0x7e07e0b76d, 0xb40e8167887f038000, 9925, 0x70369cb821a54⟩,
  ⟨0x7e07e0b76b, 0xac0e8167887f038000, 9684, 0x70369b1c82a54⟩,
  ⟨0x7e07e0b767, 0x9c0e8167887f038000, 8086, 0x70691cb328a54⟩,
  ⟨0x7e07e0b75e, 0x780e8167887f038000, 11277, 0x6738cb42910a5⟩,
  ⟨0x7e07e0b757, 0x5c0e8167887f038000, 11354, 0x760bc982413a5⟩,
]

private theorem ok107 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 11, 29]
      moves107 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node107 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 11, 29] :=
  nodeCovered_of_slice ok107

private def moves108 : List LeafMove := [
  ⟨0x7e07e0b73d, 0xf40e0167887f038000, 9775, 0x36c7842091a5b⟩,
  ⟨0x7e07e0b73b, 0xec0e0167887f038000, 9776, 0x36c7841092b5a⟩,
  ⟨0x7e07e0b737, 0xdc0e0167887f038000, 4794, 0xc7634210985ab⟩,
  ⟨0x7e07e0b72f, 0xbc0e0167887f038000, 12019, 0x73c691028b4a5⟩,
]

private theorem ok108 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 11, 28]
      moves108 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node108 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 11, 28] :=
  nodeCovered_of_slice ok108

private def moves109 : List LeafMove := [
  ⟨0x7e07e0b6fc, 0xf00d8167887f038000, 11761, 0x673c8910b4a52⟩,
  ⟨0x7e07e0b6f5, 0xd40d8167887f038000, 11669, 0x760c9813b4a25⟩,
  ⟨0x7e07e0b6ed, 0xb40d8167887f038000, 9684, 0x70369c1b82a45⟩,
  ⟨0x7e07e0b6e7, 0x9c0d8167887f038000, 5866, 0x7106c9b83a254⟩,
]

private theorem ok109 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 11, 27]
      moves109 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node109 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 11, 27] :=
  nodeCovered_of_slice ok109

private def moves110 : List LeafMove := [
  ⟨0x7e07e0b67e, 0xf80c8167887f038000, 11422, 0xc3760914825ab⟩,
  ⟨0x7e07e0b677, 0xdc0c8167887f038000, 11422, 0xc0673841952ba⟩,
]

private theorem ok110 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 11, 25]
      moves110 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node110 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 11, 25] :=
  nodeCovered_of_slice ok110

private def moves111 : List LeafMove := [
  ⟨0x7e07e0b5fc, 0xf00b8167887f038000, 11339, 0x7610c93b284a5⟩,
  ⟨0x7e07e0b5f9, 0xe40b8167887f038000, 12935, 0x607813bc94a25⟩,
  ⟨0x7e07e0b5f5, 0xd40b8167887f038000, 7958, 0x7069c1b284a35⟩,
  ⟨0x7e07e0b5f3, 0xcc0b8167887f038000, 5936, 0x71069cb84a325⟩,
  ⟨0x7e07e0b5ed, 0xb40b8167887f038000, 8086, 0x70691bc328a45⟩,
  ⟨0x7e07e0b5eb, 0xac0b8167887f038000, 5866, 0x7106b9c83a245⟩,
  ⟨0x7e07e0b5e7, 0x9c0b8167887f038000, 5412, 0x71069cb28a354⟩,
  ⟨0x7e07e0b5dd, 0x740b8167887f038000, 11354, 0x760cb982413a5⟩,
]

private theorem ok111 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 11, 23]
      moves111 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node111 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 11, 23] :=
  nodeCovered_of_slice ok111

private def moves112 : List LeafMove := [
  ⟨0x7e07e0b57e, 0xf80a8167887f038000, 4792, 0xc7602143985ba⟩,
  ⟨0x7e07e0b57d, 0xf40a8167887f038000, 9773, 0x7c6924381a5b⟩,
  ⟨0x7e07e0b57b, 0xec0a8167887f038000, 9773, 0x7c6913482b5a⟩,
  ⟨0x7e07e0b577, 0xdc0a8167887f038000, 5946, 0x70c691248a3b5⟩,
  ⟨0x7e07e0b56f, 0xbc0a8167887f038000, 5946, 0x70c692138b4a5⟩,
]

private theorem ok112 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 11, 21]
      moves112 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node112 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 11, 21] :=
  nodeCovered_of_slice ok112

end IndependentCoreHeavy0004
