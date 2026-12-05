import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0005

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves069 : List LeafMove := [
  ⟨0x7e381f86fc, 0xf00dc700778f038000, 192, 0x6439bca587102⟩,
  ⟨0x7e381f86f9, 0xe40dc700778f038000, 4687, 0x4360a875cb912⟩,
  ⟨0x7e381f86ed, 0xb40dc700778f038000, 255, 0x639cba5487021⟩,
  ⟨0x7e381f86eb, 0xac0dc700778f038000, 2057, 0x365410cb87a92⟩,
  ⟨0x7e381f86e7, 0x9c0dc700778f038000, 115, 0x65b43a9c10872⟩,
  ⟨0x7e381f86dd, 0x740dc700778f038000, 673, 0x6439cba870521⟩,
  ⟨0x7e381f86db, 0x6c0dc700778f038000, 4444, 0x4369cb1087a52⟩,
  ⟨0x7e381f86cf, 0x3c0dc700778f038000, 2679, 0x63c9a87b41052⟩,
]

private theorem ok069 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 7, 56, 27]
      moves069 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node069 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 7, 56, 27] :=
  nodeCovered_of_slice ok069

private def moves070 : List LeafMove := [
  ⟨0x7e381f867e, 0xf80cc700778f038000, 523, 0x6c4395a87b021⟩,
  ⟨0x7e381f866f, 0xbc0cc700778f038000, 2478, 0x6c3940587ab21⟩,
  ⟨0x7e381f865f, 0x7c0cc700778f038000, 9673, 0xc643987a0b521⟩,
]

private theorem ok070 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 7, 56, 25]
      moves070 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node070 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 7, 56, 25] :=
  nodeCovered_of_slice ok070

private def moves071 : List LeafMove := [
  ⟨0x7e381f83f9, 0xe407c700778f038000, 288, 0x63b954ca87021⟩,
  ⟨0x7e381f83f3, 0xcc07c700778f038000, 115, 0x63c54a9b10872⟩,
  ⟨0x7e381f83db, 0x6c07c700778f038000, 2679, 0x63b9a87c41052⟩,
  ⟨0x7e381f83d7, 0x5c07c700778f038000, 993, 0x6cb439a210875⟩,
  ⟨0x7e381f83cf, 0x3c07c700778f038000, 10557, 0x3687a9210cb54⟩,
]

private theorem ok071 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 7, 56, 15]
      moves071 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node071 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 7, 56, 15] :=
  nodeCovered_of_slice ok071

private def moves072 : List LeafMove := [
  ⟨0x7e381f82fd, 0xf405c700778f038000, 3740, 0x6c390a5487b12⟩,
  ⟨0x7e381f82fb, 0xec05c700778f038000, 4309, 0x6c398754a10b2⟩,
  ⟨0x7e381f82f7, 0xdc05c700778f038000, 7195, 0x6c9103a8754b2⟩,
  ⟨0x7e381f82df, 0x7c05c700778f038000, 4516, 0x63c910a874b25⟩,
]

private theorem ok072 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 7, 56, 11]
      moves072 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node072 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 7, 56, 11] :=
  nodeCovered_of_slice ok072

private def moves073 : List LeafMove := [
  ⟨0x7e381f81fb, 0xec03c700778f038000, 7001, 0x6c910543a87b2⟩,
  ⟨0x7e381f81df, 0x7c03c700778f038000, 3039, 0xc6a872109435b⟩,
]

private theorem ok073 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 7, 56, 7]
      moves073 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node073 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 7, 56, 7] :=
  nodeCovered_of_slice ok073

end IndependentCoreHeavy0005
