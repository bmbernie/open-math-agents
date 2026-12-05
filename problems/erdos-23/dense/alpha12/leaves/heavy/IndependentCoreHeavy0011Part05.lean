import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0011

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves048 : List LeafMove := [
  ⟨0x7e07e192fc, 0xf0058337887f038000, 10756, 0x97863c40ab251⟩,
  ⟨0x7e07e192fa, 0xe8058337887f038000, 12305, 0x39786014c5ab2⟩,
  ⟨0x7e07e192f9, 0xe4058337887f038000, 4496, 0x397864c1b5a2⟩,
  ⟨0x7e07e192f6, 0xd8058337887f038000, 12723, 0x8976c3041ba52⟩,
  ⟨0x7e07e192f5, 0xd4058337887f038000, 7616, 0x970864c3a25b1⟩,
  ⟨0x7e07e192f3, 0xcc058337887f038000, 7064, 0x9786314c5ab2⟩,
  ⟨0x7e07e192ee, 0xb8058337887f038000, 7616, 0x863971c0b52a4⟩,
  ⟨0x7e07e192ed, 0xb4058337887f038000, 12845, 0x897630cba4152⟩,
  ⟨0x7e07e192eb, 0xac058337887f038000, 4495, 0x397861c4a5b2⟩,
  ⟨0x7e07e192e7, 0x9c058337887f038000, 10756, 0x86970c13ba524⟩,
  ⟨0x7e07e192de, 0x78058337887f038000, 7064, 0x38697041c2ba5⟩,
  ⟨0x7e07e192dd, 0x74058337887f038000, 4495, 0x3086974c1b2a5⟩,
  ⟨0x7e07e192db, 0x6c058337887f038000, 12879, 0x89763041cba52⟩,
  ⟨0x7e07e192d7, 0x5c058337887f038000, 12305, 0x8697341c2ba5⟩,
  ⟨0x7e07e192cf, 0x3c058337887f038000, 4496, 0x3086971c4a2b5⟩,
]

private theorem ok048 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 25, 11]
      moves048 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node048 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 25, 11] :=
  nodeCovered_of_slice ok048

private def moves049 : List LeafMove := [
  ⟨0x7e07e191fa, 0xe8038337887f038000, 10264, 0x97860143c2b5a⟩,
  ⟨0x7e07e191f9, 0xe4038337887f038000, 7446, 0x97086c43a521b⟩,
  ⟨0x7e07e191ee, 0xb8038337887f038000, 9852, 0x9786021c34a5b⟩,
  ⟨0x7e07e191eb, 0xac038337887f038000, 10665, 0x86970c31ba542⟩,
  ⟨0x7e07e191e7, 0x9c038337887f038000, 10802, 0x86097c21b543a⟩,
  ⟨0x7e07e191de, 0x78038337887f038000, 10713, 0x869704321cab5⟩,
  ⟨0x7e07e191db, 0x6c038337887f038000, 12306, 0x8697431c2ba5⟩,
  ⟨0x7e07e191cf, 0x3c038337887f038000, 12310, 0x8697321c4ab5⟩,
]

private theorem ok049 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 25, 7]
      moves049 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node049 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 25, 7] :=
  nodeCovered_of_slice ok049

private def moves051 : List LeafMove := [
  ⟨0x7e07e0fe38, 0xe01c01f7887f038000, 10921, 0x9738654acb210⟩,
  ⟨0x7e07e0fe31, 0xc41c01f7887f038000, 9693, 0x8697a5430cb21⟩,
  ⟨0x7e07e0fe19, 0x641c01f7887f038000, 10199, 0x86973a04cb215⟩,
  ⟨0x7e07e0fe13, 0x4c1c01f7887f038000, 10264, 0x86974310a5b2c⟩,
  ⟨0x7e07e0fe0b, 0x2c1c01f7887f038000, 7446, 0x86397a10c254b⟩,
  ⟨0x7e07e0fe07, 0x1c1c01f7887f038000, 9984, 0x97862103ab54c⟩,
]

private theorem ok051 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 15, 56]
      moves051 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node051 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 15, 56] :=
  nodeCovered_of_slice ok051

private def moves052 : List LeafMove := [
  ⟨0x7e07e0fc78, 0xe01881f7887f038000, 9693, 0x8697a5430bc21⟩,
  ⟨0x7e07e0fc72, 0xc81881f7887f038000, 10035, 0x8697a5410cb32⟩,
  ⟨0x7e07e0fc71, 0xc41881f7887f038000, 7638, 0x9708654acb213⟩,
  ⟨0x7e07e0fc5a, 0x681881f7887f038000, 10263, 0x86974310a5b2c⟩,
  ⟨0x7e07e0fc59, 0x641881f7887f038000, 7610, 0x970863a4c21b5⟩,
  ⟨0x7e07e0fc56, 0x581881f7887f038000, 10547, 0x97864210a5b3c⟩,
  ⟨0x7e07e0fc53, 0x4c1881f7887f038000, 10756, 0x86970a14cb325⟩,
  ⟨0x7e07e0fc4e, 0x381881f7887f038000, 10200, 0x97862130ab54c⟩,
  ⟨0x7e07e0fc4b, 0x2c1881f7887f038000, 9979, 0x97860a13c254b⟩,
  ⟨0x7e07e0fc47, 0x1c1881f7887f038000, 10802, 0x86097a21c354b⟩,
]

private theorem ok052 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 15, 49]
      moves052 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node052 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 15, 49] :=
  nodeCovered_of_slice ok052

private def moves053 : List LeafMove := [
  ⟨0x7e07e0f678, 0xe00c81f7887f038000, 10199, 0x86973a04bc215⟩,
  ⟨0x7e07e0f672, 0xc80c81f7887f038000, 10263, 0x86974301a5c2b⟩,
  ⟨0x7e07e0f671, 0xc40c81f7887f038000, 7610, 0x970863a4b21c5⟩,
  ⟨0x7e07e0f66a, 0xa80c81f7887f038000, 7459, 0x86397a102cb54⟩,
  ⟨0x7e07e0f669, 0xa40c81f7887f038000, 10499, 0x869703acb5421⟩,
  ⟨0x7e07e0f666, 0x980c81f7887f038000, 10015, 0x97862103a5c4b⟩,
  ⟨0x7e07e0f663, 0x8c0c81f7887f038000, 9931, 0x97860a13bc254⟩,
  ⟨0x7e07e0f65a, 0x680c81f7887f038000, 7061, 0x38697410a2cb5⟩,
  ⟨0x7e07e0f659, 0x640c81f7887f038000, 4466, 0x3086974a21cb5⟩,
  ⟨0x7e07e0f656, 0x580c81f7887f038000, 10320, 0x869743021acb5⟩,
  ⟨0x7e07e0f653, 0x4c0c81f7887f038000, 12305, 0x8697431a2cb5⟩,
  ⟨0x7e07e0f64e, 0x380c81f7887f038000, 7066, 0x38697021a4bc5⟩,
  ⟨0x7e07e0f64b, 0x2c0c81f7887f038000, 4496, 0x3086971a4b2c5⟩,
  ⟨0x7e07e0f647, 0x1c0c81f7887f038000, 12310, 0x8697321a4bc5⟩,
]

private theorem ok053 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 15, 25]
      moves053 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node053 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 15, 25] :=
  nodeCovered_of_slice ok053

private def moves054 : List LeafMove := [
  ⟨0x7e07e0f4f8, 0xe00981f7887f038000, 10264, 0x86974310a5c2b⟩,
  ⟨0x7e07e0f4f4, 0xd00981f7887f038000, 10547, 0x97864102a5c3b⟩,
  ⟨0x7e07e0f4f1, 0xc40981f7887f038000, 10756, 0x86970a14bc325⟩,
  ⟨0x7e07e0f4ec, 0xb00981f7887f038000, 10015, 0x97861023a4b5c⟩,
  ⟨0x7e07e0f4e9, 0xa40981f7887f038000, 9931, 0x97860a13cb245⟩,
  ⟨0x7e07e0f4e5, 0x940981f7887f038000, 10797, 0x86097a213cb54⟩,
  ⟨0x7e07e0f4e3, 0x8c0981f7887f038000, 10831, 0x869710acb5432⟩,
  ⟨0x7e07e0f4dc, 0x700981f7887f038000, 10320, 0x869743210abc5⟩,
  ⟨0x7e07e0f4d9, 0x640981f7887f038000, 12305, 0x8697431a2bc5⟩,
  ⟨0x7e07e0f4d5, 0x540981f7887f038000, 12308, 0x8697421a3cb5⟩,
  ⟨0x7e07e0f4d3, 0x4c0981f7887f038000, 9980, 0x1086974a32cb5⟩,
  ⟨0x7e07e0f4cd, 0x340981f7887f038000, 12309, 0x8697312a4bc5⟩,
  ⟨0x7e07e0f4cb, 0x2c0981f7887f038000, 10012, 0x1086973a4b2c5⟩,
  ⟨0x7e07e0f4c7, 0x1c0981f7887f038000, 10217, 0x108697a24b3c5⟩,
]

private theorem ok054 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 15, 19]
      moves054 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node054 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 15, 19] :=
  nodeCovered_of_slice ok054

private def moves055 : List LeafMove := [
  ⟨0x7e07e0f2f8, 0xe00581f7887f038000, 7446, 0x86397a10b254c⟩,
  ⟨0x7e07e0f2f4, 0xd00581f7887f038000, 10200, 0x97861032ac54b⟩,
  ⟨0x7e07e0f2f1, 0xc40581f7887f038000, 9979, 0x97860a13b254c⟩,
  ⟨0x7e07e0f2dc, 0x700581f7887f038000, 7066, 0x38697210a4cb5⟩,
  ⟨0x7e07e0f2d9, 0x640581f7887f038000, 4496, 0x3086971a4c2b5⟩,
  ⟨0x7e07e0f2d5, 0x540581f7887f038000, 12309, 0x8697321a4cb5⟩,
  ⟨0x7e07e0f2d3, 0x4c0581f7887f038000, 10012, 0x1086973a4c2b5⟩,
  ⟨0x7e07e0f2cd, 0x340581f7887f038000, 9332, 0x97308621acb54⟩,
  ⟨0x7e07e0f2cb, 0x2c0581f7887f038000, 10853, 0x8697103acb254⟩,
  ⟨0x7e07e0f2c7, 0x1c0581f7887f038000, 4567, 0x97108632acb54⟩,
]

private theorem ok055 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 15, 11]
      moves055 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node055 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 15, 11] :=
  nodeCovered_of_slice ok055

private def moves056 : List LeafMove := [
  ⟨0x7e07e0f1f8, 0xe00381f7887f038000, 9984, 0x97862103ac54b⟩,
  ⟨0x7e07e0f1f1, 0xc40381f7887f038000, 10802, 0x86097a21b354c⟩,
  ⟨0x7e07e0f1d9, 0x640381f7887f038000, 12310, 0x8697321a4cb5⟩,
  ⟨0x7e07e0f1d3, 0x4c0381f7887f038000, 10217, 0x108697a24c3b5⟩,
  ⟨0x7e07e0f1cb, 0x2c0381f7887f038000, 4567, 0x97108632abc54⟩,
  ⟨0x7e07e0f1c7, 0x1c0381f7887f038000, 10908, 0x8697210acb354⟩,
]

private theorem ok056 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 15, 7]
      moves056 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node056 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 15, 7] :=
  nodeCovered_of_slice ok056

end IndependentCoreHeavy0011
