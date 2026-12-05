import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0004

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves035 : List LeafMove := [
  ⟨0x7e07e1fe29, 0xa41c03e7887f038000, 8555, 0xa63785049bc21⟩,
  ⟨0x7e07e1fe23, 0x8c1c03e7887f038000, 4793, 0xa6754310892bc⟩,
  ⟨0x7e07e1fe0b, 0x2c1c03e7887f038000, 9774, 0x36a7841095b2c⟩,
  ⟨0x7e07e1fe07, 0x1c1c03e7887f038000, 8273, 0x7a69210438b5c⟩,
]

private theorem ok035 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 31, 56]
      moves035 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node035 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 31, 56] :=
  nodeCovered_of_slice ok035

private def moves036 : List LeafMove := [
  ⟨0x7e07e1fa78, 0xe01483e7887f038000, 8555, 0xa63785049cb21⟩,
  ⟨0x7e07e1fa72, 0xc81483e7887f038000, 4792, 0xa6754310892cb⟩,
  ⟨0x7e07e1fa71, 0xc41483e7887f038000, 11388, 0xa06785439cb21⟩,
  ⟨0x7e07e1fa6a, 0xa81483e7887f038000, 11418, 0xa3675810942cb⟩,
  ⟨0x7e07e1fa66, 0x981483e7887f038000, 4794, 0xa7653021984cb⟩,
  ⟨0x7e07e1fa63, 0x8c1483e7887f038000, 11422, 0xa0675831942bc⟩,
  ⟨0x7e07e1fa5a, 0x681483e7887f038000, 9773, 0x36a7841095b2c⟩,
  ⟨0x7e07e1fa56, 0x581483e7887f038000, 8274, 0x7a69021348b5c⟩,
  ⟨0x7e07e1fa53, 0x4c1483e7887f038000, 9775, 0x7a6914385b2c⟩,
  ⟨0x7e07e1fa4e, 0x381483e7887f038000, 12019, 0x73a692108b5c4⟩,
  ⟨0x7e07e1fa47, 0x1c1483e7887f038000, 5945, 0x70a692138b5c4⟩,
]

private theorem ok036 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 31, 41]
      moves036 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node036 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 31, 41] :=
  nodeCovered_of_slice ok036

private def moves037 : List LeafMove := [
  ⟨0x7e07e1f8f8, 0xe01183e7887f038000, 4793, 0xa6754310892cb⟩,
  ⟨0x7e07e1f8ec, 0xb01183e7887f038000, 4794, 0xa7653210984bc⟩,
  ⟨0x7e07e1f8e9, 0xa41183e7887f038000, 11422, 0xa0675831942cb⟩,
  ⟨0x7e07e1f8e5, 0x941183e7887f038000, 8556, 0xa70695218cb43⟩,
  ⟨0x7e07e1f8dc, 0x701183e7887f038000, 8275, 0x7a69102438b5c⟩,
  ⟨0x7e07e1f8d9, 0x641183e7887f038000, 9776, 0x7a6914385b2c⟩,
  ⟨0x7e07e1f8cd, 0x341183e7887f038000, 5946, 0x70a691238b5c4⟩,
]

private theorem ok037 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 31, 35]
      moves037 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node037 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 31, 35] :=
  nodeCovered_of_slice ok037

private def moves038 : List LeafMove := [
  ⟨0x7e07e1f66a, 0xa80c83e7887f038000, 9773, 0x36a7840195c2b⟩,
  ⟨0x7e07e1f666, 0x980c83e7887f038000, 8275, 0x7a69210438c5b⟩,
  ⟨0x7e07e1f663, 0x8c0c83e7887f038000, 9776, 0x7a6914385c2b⟩,
]

private theorem ok038 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 31, 25]
      moves038 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node038 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 31, 25] :=
  nodeCovered_of_slice ok038

private def moves039 : List LeafMove := [
  ⟨0x7e07e1f2f8, 0xe00583e7887f038000, 9774, 0x36a7841095c2b⟩,
  ⟨0x7e07e1f2f4, 0xd00583e7887f038000, 8274, 0x7a69210438c5b⟩,
  ⟨0x7e07e1f2f1, 0xc40583e7887f038000, 9775, 0x7a6913485c2b⟩,
  ⟨0x7e07e1f2ec, 0xb00583e7887f038000, 12019, 0x73a691028c5b4⟩,
  ⟨0x7e07e1f2e5, 0x940583e7887f038000, 5946, 0x70a692138c5b4⟩,
]

private theorem ok039 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 31, 11]
      moves039 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node039 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 31, 11] :=
  nodeCovered_of_slice ok039

private def moves040 : List LeafMove := [
  ⟨0x7e07e1f1f8, 0xe00383e7887f038000, 8273, 0x7a69210438c5b⟩,
  ⟨0x7e07e1f1e9, 0xa40383e7887f038000, 5945, 0x70a692138c5b4⟩,
]

private theorem ok040 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 31, 7]
      moves040 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node040 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 31, 7] :=
  nodeCovered_of_slice ok040

private def moves042 : List LeafMove := [
  ⟨0x7e07e1bf38, 0xe01e0367887f038000, 5411, 0x64378ab59c102⟩,
  ⟨0x7e07e1bf2c, 0xb01e0367887f038000, 8463, 0x6378a524b9c10⟩,
  ⟨0x7e07e1bf29, 0xa41e0367887f038000, 8086, 0x63785ba049c21⟩,
  ⟨0x7e07e1bf25, 0x941e0367887f038000, 11694, 0x67a852043b9c1⟩,
  ⟨0x7e07e1bf23, 0x8c1e0367887f038000, 11695, 0x678b510a439c2⟩,
  ⟨0x7e07e1bf1c, 0x701e0367887f038000, 5865, 0x6437a8b92c510⟩,
  ⟨0x7e07e1bf19, 0x641e0367887f038000, 5866, 0x6437b8a90c521⟩,
  ⟨0x7e07e1bf0d, 0x341e0367887f038000, 9365, 0x637802ba94c15⟩,
  ⟨0x7e07e1bf0b, 0x2c1e0367887f038000, 11761, 0x673b8910a4c52⟩,
  ⟨0x7e07e1bf07, 0x1c1e0367887f038000, 11024, 0x769b210a843c5⟩,
]

private theorem ok042 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 27, 60]
      moves042 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node042 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 27, 60] :=
  nodeCovered_of_slice ok042

private def moves043 : List LeafMove := [
  ⟨0x7e07e1be6c, 0xb01c8367887f038000, 7958, 0x6378a5b490c21⟩,
  ⟨0x7e07e1be6a, 0xa81c8367887f038000, 11354, 0x673ab894051c2⟩,
  ⟨0x7e07e1be66, 0x981c8367887f038000, 11852, 0x67851ba4390c2⟩,
  ⟨0x7e07e1be65, 0x941c8367887f038000, 12270, 0x6078a5b439c21⟩,
  ⟨0x7e07e1be63, 0x8c1c8367887f038000, 11450, 0x7609ba84315c2⟩,
  ⟨0x7e07e1be5c, 0x701c8367887f038000, 5936, 0x64378ab90c251⟩,
  ⟨0x7e07e1be4e, 0x381c8367887f038000, 9304, 0x63781b9a40c25⟩,
  ⟨0x7e07e1be4d, 0x341c8367887f038000, 9962, 0x63078ab94c251⟩,
  ⟨0x7e07e1be47, 0x1c1c8367887f038000, 11904, 0x67189ba432c5⟩,
]

private theorem ok043 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 27, 57]
      moves043 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node043 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 27, 57] :=
  nodeCovered_of_slice ok043

private def moves044 : List LeafMove := [
  ⟨0x7e07e1be3c, 0xf01c0367887f038000, 5411, 0x64378ac59b102⟩,
  ⟨0x7e07e1be2d, 0xb41c0367887f038000, 7961, 0x6378ca5409b21⟩,
  ⟨0x7e07e1be2b, 0xac1c0367887f038000, 12383, 0x7639ca10854b2⟩,
  ⟨0x7e07e1be27, 0x9c1c0367887f038000, 11024, 0x678c543a910b2⟩,
  ⟨0x7e07e1be1d, 0x741c0367887f038000, 5852, 0x64378ca90b521⟩,
  ⟨0x7e07e1be0f, 0x3c1c0367887f038000, 11904, 0x376498ca105b2⟩,
]

private theorem ok044 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 27, 56]
      moves044 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node044 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 27, 56] :=
  nodeCovered_of_slice ok044

private def moves045 : List LeafMove := [
  ⟨0x7e07e1bb78, 0xe0168367887f038000, 7961, 0x6378ba5409c21⟩,
  ⟨0x7e07e1bb74, 0xd0168367887f038000, 11336, 0x67a54823b90c1⟩,
  ⟨0x7e07e1bb72, 0xc8168367887f038000, 11336, 0x67b45813a90c2⟩,
  ⟨0x7e07e1bb71, 0xc4168367887f038000, 12256, 0x607854ba39c21⟩,
  ⟨0x7e07e1bb6c, 0xb0168367887f038000, 11669, 0x673a8952b0c41⟩,
  ⟨0x7e07e1bb6a, 0xa8168367887f038000, 12934, 0x736951ba80c42⟩,
  ⟨0x7e07e1bb69, 0xa4168367887f038000, 9684, 0x63078a5b94c21⟩,
  ⟨0x7e07e1bb66, 0x98168367887f038000, 11336, 0x76a21950b83c4⟩,
  ⟨0x7e07e1bb65, 0x94168367887f038000, 11669, 0x760a9825b3c14⟩,
  ⟨0x7e07e1bb63, 0x8c168367887f038000, 12934, 0x607815ab93c24⟩,
  ⟨0x7e07e1bb5c, 0x70168367887f038000, 12934, 0x736942ab80c51⟩,
  ⟨0x7e07e1bb5a, 0x68168367887f038000, 11669, 0x673b8941a0c52⟩,
  ⟨0x7e07e1bb59, 0x64168367887f038000, 9684, 0x63078b4a95c12⟩,
  ⟨0x7e07e1bb56, 0x58168367887f038000, 11336, 0x76b12940a83c5⟩,
  ⟨0x7e07e1bb55, 0x54168367887f038000, 12934, 0x607824ba93c15⟩,
  ⟨0x7e07e1bb53, 0x4c168367887f038000, 11669, 0x760b9814a3c25⟩,
  ⟨0x7e07e1bb4e, 0x38168367887f038000, 12256, 0x736921ba08c54⟩,
  ⟨0x7e07e1bb4d, 0x34168367887f038000, 9684, 0x70369a2b81c54⟩,
  ⟨0x7e07e1bb4b, 0x2c168367887f038000, 9684, 0x70369b1a82c45⟩,
  ⟨0x7e07e1bb47, 0x1c168367887f038000, 7961, 0x7069ba2138c54⟩,
]

private theorem ok045 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 27, 45]
      moves045 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node045 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 27, 45] :=
  nodeCovered_of_slice ok045

end IndependentCoreHeavy0004
