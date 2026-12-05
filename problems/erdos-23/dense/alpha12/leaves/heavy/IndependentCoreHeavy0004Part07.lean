import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0004

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves084 : List LeafMove := [
  ⟨0x7e07e0fe78, 0xe01c81e7887f038000, 7974, 0x637a854b90c21⟩,
  ⟨0x7e07e0fe72, 0xc81c81e7887f038000, 11339, 0x6754a81b390c2⟩,
  ⟨0x7e07e0fe71, 0xc41c81e7887f038000, 12266, 0x607a854b39c21⟩,
  ⟨0x7e07e0fe5a, 0x681c81e7887f038000, 12935, 0x736941ba80c52⟩,
  ⟨0x7e07e0fe59, 0x641c81e7887f038000, 9683, 0x63078a4b95c21⟩,
  ⟨0x7e07e0fe56, 0x581c81e7887f038000, 11339, 0x7621b94a083c5⟩,
  ⟨0x7e07e0fe53, 0x4c1c81e7887f038000, 12935, 0x607814ab93c25⟩,
  ⟨0x7e07e0fe4e, 0x381c81e7887f038000, 12266, 0x736b921a08c54⟩,
  ⟨0x7e07e0fe4b, 0x2c1c81e7887f038000, 9683, 0x70369b1a82c54⟩,
  ⟨0x7e07e0fe47, 0x1c1c81e7887f038000, 7974, 0x706b921a83c54⟩,
]

private theorem ok084 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 15, 57]
      moves084 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node084 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 15, 57] :=
  nodeCovered_of_slice ok084

private def moves085 : List LeafMove := [
  ⟨0x7e07e0fe39, 0xe41c01e7887f038000, 7974, 0x637a854c90b21⟩,
  ⟨0x7e07e0fe33, 0xcc1c01e7887f038000, 11024, 0x678a354c910b2⟩,
  ⟨0x7e07e0fe1b, 0x6c1c01e7887f038000, 11904, 0x376498ac105b2⟩,
  ⟨0x7e07e0fe17, 0x5c1c01e7887f038000, 12133, 0x76943ca2108b5⟩,
  ⟨0x7e07e0fe0f, 0x3c1c01e7887f038000, 12274, 0x7369ca2108b54⟩,
]

private theorem ok085 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 15, 56]
      moves085 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node085 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 15, 56] :=
  nodeCovered_of_slice ok085

private def moves086 : List LeafMove := [
  ⟨0x7e07e0fcf8, 0xe01981e7887f038000, 11024, 0x678a354b910c2⟩,
  ⟨0x7e07e0fcf4, 0xd01981e7887f038000, 11695, 0x769a254b108c3⟩,
  ⟨0x7e07e0fcf1, 0xc41981e7887f038000, 11761, 0x760a9854b1c23⟩,
  ⟨0x7e07e0fcdc, 0x701981e7887f038000, 11694, 0x76b923410a8c5⟩,
  ⟨0x7e07e0fcd9, 0x641981e7887f038000, 9365, 0x706943ab81c52⟩,
  ⟨0x7e07e0fcd5, 0x541981e7887f038000, 8086, 0x70692ab418c35⟩,
  ⟨0x7e07e0fcd3, 0x4c1981e7887f038000, 5866, 0x7106a9b84c235⟩,
  ⟨0x7e07e0fccd, 0x341981e7887f038000, 8463, 0x7069b231a8c54⟩,
  ⟨0x7e07e0fccb, 0x2c1981e7887f038000, 5865, 0x7106b9a83c254⟩,
  ⟨0x7e07e0fcc7, 0x1c1981e7887f038000, 5411, 0x71069ba28c543⟩,
]

private theorem ok086 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 15, 51]
      moves086 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node086 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 15, 51] :=
  nodeCovered_of_slice ok086

private def moves087 : List LeafMove := [
  ⟨0x7e07e0fc7a, 0xe81881e7887f038000, 11339, 0x6754a80c391b2⟩,
  ⟨0x7e07e0fc79, 0xe41881e7887f038000, 12266, 0x607a854c39b21⟩,
  ⟨0x7e07e0fc76, 0xd81881e7887f038000, 11695, 0x769a054c218b3⟩,
  ⟨0x7e07e0fc73, 0xcc1881e7887f038000, 11761, 0x760a9854c1b23⟩,
  ⟨0x7e07e0fc5e, 0x781881e7887f038000, 11852, 0x76904ac2183b5⟩,
  ⟨0x7e07e0fc5b, 0x6c1881e7887f038000, 9304, 0x70694a8c13b52⟩,
  ⟨0x7e07e0fc57, 0x5c1881e7887f038000, 8912, 0x7069a4c218b53⟩,
  ⟨0x7e07e0fc4f, 0x3c1881e7887f038000, 7962, 0x7069ca2183b54⟩,
]

private theorem ok087 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 15, 49]
      moves087 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node087 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 15, 49] :=
  nodeCovered_of_slice ok087

private def moves088 : List LeafMove := [
  ⟨0x7e07e0f6f8, 0xe00d81e7887f038000, 11904, 0x376498ab105c2⟩,
  ⟨0x7e07e0f6f4, 0xd00d81e7887f038000, 11852, 0x76924ab1083c5⟩,
  ⟨0x7e07e0f6f1, 0xc40d81e7887f038000, 9304, 0x70694a8b13c52⟩,
  ⟨0x7e07e0f6ec, 0xb00d81e7887f038000, 12270, 0x7369b2a108c54⟩,
  ⟨0x7e07e0f6e9, 0xa40d81e7887f038000, 9962, 0x70369ba81c524⟩,
  ⟨0x7e07e0f6e5, 0x940d81e7887f038000, 7958, 0x7069b2a183c54⟩,
  ⟨0x7e07e0f6e3, 0x8c0d81e7887f038000, 5936, 0x71069ba83c524⟩,
  ⟨0x7e07e0f6dc, 0x700d81e7887f038000, 11450, 0x6738ab91042c5⟩,
  ⟨0x7e07e0f6d5, 0x540d81e7887f038000, 11354, 0x760ba981324c5⟩,
]

private theorem ok088 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 15, 27]
      moves088 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node088 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 15, 27] :=
  nodeCovered_of_slice ok088

private def moves089 : List LeafMove := [
  ⟨0x7e07e0f67a, 0xe80c81e7887f038000, 12935, 0x736940ca81b52⟩,
  ⟨0x7e07e0f679, 0xe40c81e7887f038000, 9683, 0x63078a4c95b21⟩,
  ⟨0x7e07e0f676, 0xd80c81e7887f038000, 11694, 0x76c903421a8b5⟩,
  ⟨0x7e07e0f673, 0xcc0c81e7887f038000, 9365, 0x706943ac81b52⟩,
  ⟨0x7e07e0f66e, 0xb80c81e7887f038000, 12270, 0x7369c0a218b45⟩,
  ⟨0x7e07e0f66b, 0xac0c81e7887f038000, 9962, 0x70369ca81b425⟩,
  ⟨0x7e07e0f667, 0x9c0c81e7887f038000, 8912, 0x7069c3a218b45⟩,
  ⟨0x7e07e0f65e, 0x780c81e7887f038000, 11450, 0x6738ac92140b5⟩,
  ⟨0x7e07e0f657, 0x5c0c81e7887f038000, 11038, 0x7609ca21843b5⟩,
]

private theorem ok089 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 15, 25]
      moves089 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node089 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 15, 25] :=
  nodeCovered_of_slice ok089

private def moves090 : List LeafMove := [
  ⟨0x7e07e0f5f8, 0xe00b81e7887f038000, 12133, 0x76943ba2108c5⟩,
  ⟨0x7e07e0f5f1, 0xc40b81e7887f038000, 8912, 0x7069a4b218c53⟩,
  ⟨0x7e07e0f5e9, 0xa40b81e7887f038000, 8912, 0x7069b3a218c54⟩,
  ⟨0x7e07e0f5e3, 0x8c0b81e7887f038000, 5412, 0x71069ba28c543⟩,
  ⟨0x7e07e0f5d9, 0x640b81e7887f038000, 11038, 0x7609ba21843c5⟩,
]

private theorem ok090 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 15, 23]
      moves090 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node090 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 15, 23] :=
  nodeCovered_of_slice ok090

private def moves091 : List LeafMove := [
  ⟨0x7e07e0f4fc, 0xf00981e7887f038000, 11339, 0x7610c94a283b5⟩,
  ⟨0x7e07e0f4f9, 0xe40981e7887f038000, 12935, 0x607814ac93b25⟩,
  ⟨0x7e07e0f4f5, 0xd40981e7887f038000, 8086, 0x70691ac428b35⟩,
  ⟨0x7e07e0f4f3, 0xcc0981e7887f038000, 5866, 0x7106a9c84b235⟩,
  ⟨0x7e07e0f4ed, 0xb40981e7887f038000, 7958, 0x7069c1a283b45⟩,
  ⟨0x7e07e0f4eb, 0xac0981e7887f038000, 5936, 0x71069ca83b425⟩,
  ⟨0x7e07e0f4e7, 0x9c0981e7887f038000, 5412, 0x71069ca28b453⟩,
  ⟨0x7e07e0f4dd, 0x740981e7887f038000, 11354, 0x760ca982314b5⟩,
]

private theorem ok091 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 15, 19]
      moves091 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node091 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 15, 19] :=
  nodeCovered_of_slice ok091

private def moves092 : List LeafMove := [
  ⟨0x7e07e0f3f8, 0xe00781e7887f038000, 12274, 0x7369ba2108c54⟩,
  ⟨0x7e07e0f3f1, 0xc40781e7887f038000, 7962, 0x7069ba2183c54⟩,
]

private theorem ok092 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 15, 15]
      moves092 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node092 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 15, 15] :=
  nodeCovered_of_slice ok092

private def moves093 : List LeafMove := [
  ⟨0x7e07e0f2fc, 0xf00581e7887f038000, 12266, 0x736c910a28b54⟩,
  ⟨0x7e07e0f2f9, 0xe40581e7887f038000, 9683, 0x70369c1a82b54⟩,
  ⟨0x7e07e0f2f5, 0xd40581e7887f038000, 8463, 0x7069c132a8b54⟩,
  ⟨0x7e07e0f2f3, 0xcc0581e7887f038000, 5865, 0x7106c9a83b254⟩,
]

private theorem ok093 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 15, 11]
      moves093 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node093 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 15, 11] :=
  nodeCovered_of_slice ok093

private def moves094 : List LeafMove := [
  ⟨0x7e07e0f1f9, 0xe40381e7887f038000, 7974, 0x706c921a83b54⟩,
  ⟨0x7e07e0f1f3, 0xcc0381e7887f038000, 5411, 0x71069ca28b543⟩,
]

private theorem ok094 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 15, 7]
      moves094 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node094 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 15, 7] :=
  nodeCovered_of_slice ok094

end IndependentCoreHeavy0004
