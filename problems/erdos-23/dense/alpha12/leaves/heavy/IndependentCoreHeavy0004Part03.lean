import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0004

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves046 : List LeafMove := [
  ⟨0x7e07e1bb3c, 0xf0160367887f038000, 8463, 0x6378a524c9b10⟩,
  ⟨0x7e07e1bb39, 0xe4160367887f038000, 7958, 0x6378a5c490b21⟩,
  ⟨0x7e07e1bb35, 0xd4160367887f038000, 11336, 0x67a53824c90b1⟩,
  ⟨0x7e07e1bb33, 0xcc160367887f038000, 11044, 0x67853ca4910b2⟩,
  ⟨0x7e07e1bb2d, 0xb4160367887f038000, 11669, 0x673a8952c0b41⟩,
  ⟨0x7e07e1bb2b, 0xac160367887f038000, 8525, 0x63785a9c10b24⟩,
  ⟨0x7e07e1bb27, 0x9c160367887f038000, 11694, 0x76a925310c8b4⟩,
  ⟨0x7e07e1bb1d, 0x74160367887f038000, 12714, 0x73692a8c04b51⟩,
  ⟨0x7e07e1bb1b, 0x6c160367887f038000, 11903, 0x67389410cab52⟩,
  ⟨0x7e07e1bb17, 0x5c160367887f038000, 11852, 0x76923ca1084b5⟩,
  ⟨0x7e07e1bb0f, 0x3c160367887f038000, 12270, 0x7369a2c108b54⟩,
]

private theorem ok046 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 27, 44]
      moves046 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node046 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 27, 44] :=
  nodeCovered_of_slice ok046

private def moves047 : List LeafMove := [
  ⟨0x7e07e1baf8, 0xe0158367887f038000, 12383, 0x7639ba10854c2⟩,
  ⟨0x7e07e1baf4, 0xd0158367887f038000, 11044, 0x67854ba3910c2⟩,
  ⟨0x7e07e1baf1, 0xc4158367887f038000, 11277, 0x7609ba13854c2⟩,
  ⟨0x7e07e1baec, 0xb0158367887f038000, 8525, 0x63785a9b10c24⟩,
  ⟨0x7e07e1bae5, 0x94158367887f038000, 12714, 0x60785a9b31c24⟩,
  ⟨0x7e07e1badc, 0x70158367887f038000, 8525, 0x63784b9a10c25⟩,
  ⟨0x7e07e1bad5, 0x54158367887f038000, 12714, 0x60784b9a31c25⟩,
  ⟨0x7e07e1bacd, 0x34158367887f038000, 9925, 0x70369ba812c54⟩,
  ⟨0x7e07e1bac7, 0x1c158367887f038000, 5852, 0x71069ba83c254⟩,
]

private theorem ok047 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 27, 43]
      moves047 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node047 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 27, 43] :=
  nodeCovered_of_slice ok047

private def moves048 : List LeafMove := [
  ⟨0x7e07e1ba7c, 0xf0148367887f038000, 8086, 0x63785ca049b21⟩,
  ⟨0x7e07e1ba7a, 0xe8148367887f038000, 11354, 0x673ac894150b2⟩,
  ⟨0x7e07e1ba76, 0xd8148367887f038000, 11336, 0x67c35804a91b2⟩,
  ⟨0x7e07e1ba75, 0xd4148367887f038000, 12256, 0x607853ca49b21⟩,
  ⟨0x7e07e1ba73, 0xcc148367887f038000, 11277, 0x7609ca14853b2⟩,
  ⟨0x7e07e1ba6e, 0xb8148367887f038000, 12934, 0x736950ca81b42⟩,
  ⟨0x7e07e1ba6d, 0xb4148367887f038000, 9684, 0x63078a5c94b21⟩,
  ⟨0x7e07e1ba67, 0x9c148367887f038000, 9365, 0x706935ca81b42⟩,
  ⟨0x7e07e1ba5e, 0x78148367887f038000, 12714, 0x73690c8a14b52⟩,
  ⟨0x7e07e1ba5d, 0x74148367887f038000, 9925, 0x63078ca945b21⟩,
  ⟨0x7e07e1ba57, 0x5c148367887f038000, 9304, 0x70693c8a14b52⟩,
  ⟨0x7e07e1ba4f, 0x3c148367887f038000, 9962, 0x70369ac81b524⟩,
]

private theorem ok048 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 27, 41]
      moves048 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node048 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 27, 41] :=
  nodeCovered_of_slice ok048

private def moves049 : List LeafMove := [
  ⟨0x7e07e1b9f8, 0xe0138367887f038000, 11024, 0x678b543a910c2⟩,
  ⟨0x7e07e1b9ec, 0xb0138367887f038000, 11694, 0x76a925310b8c4⟩,
  ⟨0x7e07e1b9e9, 0xa4138367887f038000, 9365, 0x706935ba81c42⟩,
  ⟨0x7e07e1b9e5, 0x94138367887f038000, 8463, 0x7069a251b8c43⟩,
  ⟨0x7e07e1b9e3, 0x8c138367887f038000, 5865, 0x7106a9b85c243⟩,
  ⟨0x7e07e1b9dc, 0x70138367887f038000, 11695, 0x769b243a108c5⟩,
  ⟨0x7e07e1b9d9, 0x64138367887f038000, 11761, 0x760b9843a1c25⟩,
  ⟨0x7e07e1b9cd, 0x34138367887f038000, 8086, 0x70692ba318c54⟩,
  ⟨0x7e07e1b9cb, 0x2c138367887f038000, 5866, 0x7106b9a83c254⟩,
  ⟨0x7e07e1b9c7, 0x1c138367887f038000, 5411, 0x71069ab28c435⟩,
]

private theorem ok049 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 27, 39]
      moves049 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node049 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 27, 39] :=
  nodeCovered_of_slice ok049

private def moves050 : List LeafMove := [
  ⟨0x7e07e1b97c, 0xf0128367887f038000, 11694, 0x67a852043c9b1⟩,
  ⟨0x7e07e1b97a, 0xe8128367887f038000, 11852, 0x67850ca4391b2⟩,
  ⟨0x7e07e1b979, 0xe4128367887f038000, 12270, 0x6078a5c439b21⟩,
  ⟨0x7e07e1b96e, 0xb8128367887f038000, 11336, 0x76a20951c83b4⟩,
  ⟨0x7e07e1b96d, 0xb4128367887f038000, 11669, 0x760a9825c3b14⟩,
  ⟨0x7e07e1b96b, 0xac128367887f038000, 12714, 0x60785a9c31b24⟩,
  ⟨0x7e07e1b967, 0x9c128367887f038000, 8463, 0x7069a251c8b43⟩,
  ⟨0x7e07e1b95e, 0x78128367887f038000, 11044, 0x76920ca1843b5⟩,
  ⟨0x7e07e1b95d, 0x74128367887f038000, 8525, 0x70692a8c43b51⟩,
  ⟨0x7e07e1b95b, 0x6c128367887f038000, 11903, 0x76098143cab25⟩,
  ⟨0x7e07e1b94f, 0x3c128367887f038000, 7958, 0x7069a2c183b54⟩,
]

private theorem ok050 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 27, 37]
      moves050 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node050 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 27, 37] :=
  nodeCovered_of_slice ok050

private def moves051 : List LeafMove := [
  ⟨0x7e07e1b8fc, 0xf0118367887f038000, 11695, 0x678c510a439b2⟩,
  ⟨0x7e07e1b8f9, 0xe4118367887f038000, 11450, 0x7609ca84315b2⟩,
  ⟨0x7e07e1b8ed, 0xb4118367887f038000, 12934, 0x607815ac93b24⟩,
  ⟨0x7e07e1b8e7, 0x9c118367887f038000, 5865, 0x7106a9c85b243⟩,
  ⟨0x7e07e1b8dd, 0x74118367887f038000, 8525, 0x70691c8a43b52⟩,
  ⟨0x7e07e1b8cf, 0x3c118367887f038000, 5936, 0x71069ac83b524⟩,
]

private theorem ok051 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 27, 35]
      moves051 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node051 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 27, 35] :=
  nodeCovered_of_slice ok051

private def moves052 : List LeafMove := [
  ⟨0x7e07e1b778, 0xe00e8367887f038000, 5852, 0x64378ba90c521⟩,
  ⟨0x7e07e1b76c, 0xb00e8367887f038000, 12714, 0x73692a8b04c51⟩,
  ⟨0x7e07e1b76a, 0xa80e8367887f038000, 12714, 0x73691b8a04c52⟩,
  ⟨0x7e07e1b769, 0xa40e8367887f038000, 9925, 0x63078ba945c21⟩,
  ⟨0x7e07e1b766, 0x980e8367887f038000, 11044, 0x76921ba0843c5⟩,
  ⟨0x7e07e1b765, 0x940e8367887f038000, 8525, 0x70692a8b43c51⟩,
  ⟨0x7e07e1b763, 0x8c0e8367887f038000, 8525, 0x70691b8a43c52⟩,
  ⟨0x7e07e1b74e, 0x380e8367887f038000, 11277, 0x6738ba40921c5⟩,
  ⟨0x7e07e1b747, 0x1c0e8367887f038000, 12383, 0x6708ba43921c5⟩,
]

private theorem ok052 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 27, 29]
      moves052 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node052 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 27, 29] :=
  nodeCovered_of_slice ok052

private def moves053 : List LeafMove := [
  ⟨0x7e07e1b73c, 0xf00e0367887f038000, 5865, 0x6437a8c92b510⟩,
  ⟨0x7e07e1b739, 0xe40e0367887f038000, 5936, 0x64378ac90b251⟩,
  ⟨0x7e07e1b72d, 0xb40e0367887f038000, 12934, 0x736942ac80b51⟩,
  ⟨0x7e07e1b72b, 0xac0e0367887f038000, 8525, 0x63784c9a10b25⟩,
  ⟨0x7e07e1b727, 0x9c0e0367887f038000, 11695, 0x769c243a108b5⟩,
  ⟨0x7e07e1b70f, 0x3c0e0367887f038000, 11450, 0x6738ca91042b5⟩,
]

private theorem ok053 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 27, 28]
      moves053 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node053 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 27, 28] :=
  nodeCovered_of_slice ok053

end IndependentCoreHeavy0004
