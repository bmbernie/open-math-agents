import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0005

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves037 : List LeafMove := [
  ⟨0x7e386662fe, 0xf805c4c1978f038000, 2378, 0x6c39a15487b02⟩,
  ⟨0x7e386662fd, 0xf405c4c1978f038000, 3739, 0x6c3a095487b12⟩,
  ⟨0x7e386662fb, 0xec05c4c1978f038000, 9082, 0xc639a548710b2⟩,
  ⟨0x7e386662f7, 0xdc05c4c1978f038000, 9280, 0x6c1a0398754b2⟩,
  ⟨0x7e386662ef, 0xbc05c4c1978f038000, 4508, 0x63c901a875b42⟩,
  ⟨0x7e386662df, 0x7c05c4c1978f038000, 9086, 0x36ca087149b52⟩,
]

private theorem ok037 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 25, 38, 11]
      moves037 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node037 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 25, 38, 11] :=
  nodeCovered_of_slice ok037

private def moves038 : List LeafMove := [
  ⟨0x7e386661fe, 0xf803c4c1978f038000, 6999, 0x6c921543a87b0⟩,
  ⟨0x7e386661fb, 0xec03c4c1978f038000, 7000, 0x6ca01435987b2⟩,
  ⟨0x7e386661ef, 0xbc03c4c1978f038000, 3041, 0xc6879210a53b4⟩,
  ⟨0x7e386661df, 0x7c03c4c1978f038000, 3042, 0xc687a021943b5⟩,
]

private theorem ok038 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 25, 38, 7]
      moves038 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node038 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 25, 38, 7] :=
  nodeCovered_of_slice ok038

private def moves041 : List LeafMove := [
  ⟨0x7e382f4f72, 0xc81ec680b78f038000, 511, 0x6b549a387c102⟩,
  ⟨0x7e382f4f5a, 0x681ec680b78f038000, 513, 0x6b349a587c102⟩,
  ⟨0x7e382f4f56, 0x581ec680b78f038000, 3739, 0x6b492a3587c10⟩,
  ⟨0x7e382f4f55, 0x541ec680b78f038000, 9082, 0xb64a9358702c1⟩,
  ⟨0x7e382f4f53, 0x4c1ec680b78f038000, 2377, 0x6b49a05387c12⟩,
  ⟨0x7e382f4f4e, 0x381ec680b78f038000, 3741, 0x6b392a5487c10⟩,
  ⟨0x7e382f4f4d, 0x341ec680b78f038000, 9081, 0xb63a9548702c1⟩,
  ⟨0x7e382f4f4b, 0x2c1ec680b78f038000, 2379, 0x6b39a05487c12⟩,
  ⟨0x7e382f4f47, 0x1c1ec680b78f038000, 7000, 0x6b920543a87c1⟩,
]

private theorem ok041 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 11, 52, 61]
      moves041 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node041 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 11, 52, 61] :=
  nodeCovered_of_slice ok041

private def moves042 : List LeafMove := [
  ⟨0x7e382f4f35, 0xd41e4680b78f038000, 6489, 0x546a23b879c01⟩,
  ⟨0x7e382f4f33, 0xcc1e4680b78f038000, 228, 0x654c9ab387210⟩,
  ⟨0x7e382f4f1d, 0x741e4680b78f038000, 2052, 0x3462a587b9c01⟩,
  ⟨0x7e382f4f1b, 0x6c1e4680b78f038000, 194, 0x6439cba587210⟩,
  ⟨0x7e382f4f17, 0x5c1e4680b78f038000, 289, 0x64c953ba87210⟩,
  ⟨0x7e382f4f0f, 0x3c1e4680b78f038000, 329, 0x63c954ba87210⟩,
]

private theorem ok042 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 11, 52, 60]
      moves042 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node042 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 11, 52, 60] :=
  nodeCovered_of_slice ok042

private def moves043 : List LeafMove := [
  ⟨0x7e382f4ef4, 0xd01dc680b78f038000, 510, 0x6b549a387c210⟩,
  ⟨0x7e382f4edc, 0x701dc680b78f038000, 512, 0x6b349a587c210⟩,
  ⟨0x7e382f4ed5, 0x541dc680b78f038000, 2378, 0x6b4a903587c21⟩,
  ⟨0x7e382f4ed3, 0x4c1dc680b78f038000, 2675, 0x6b495873a10c2⟩,
  ⟨0x7e382f4ecd, 0x341dc680b78f038000, 2376, 0x6b3a905487c21⟩,
  ⟨0x7e382f4ecb, 0x2c1dc680b78f038000, 4310, 0x6b398754a10c2⟩,
  ⟨0x7e382f4ec7, 0x1c1dc680b78f038000, 6999, 0x6ba10354987c2⟩,
]

private theorem ok043 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 11, 52, 59]
      moves043 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node043 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 11, 52, 59] :=
  nodeCovered_of_slice ok043

private def moves044 : List LeafMove := [
  ⟨0x7e382f4e76, 0xd81cc680b78f038000, 229, 0x654c9ab387012⟩,
  ⟨0x7e382f4e75, 0xd41cc680b78f038000, 2583, 0x54690b387ca21⟩,
  ⟨0x7e382f4e73, 0xcc1cc680b78f038000, 4134, 0x5460a387bc912⟩,
  ⟨0x7e382f4e5e, 0x781cc680b78f038000, 193, 0x6439cab587021⟩,
  ⟨0x7e382f4e5d, 0x741cc680b78f038000, 2044, 0x436509b87ca21⟩,
  ⟨0x7e382f4e5b, 0x6c1cc680b78f038000, 2056, 0x3460a587bc912⟩,
  ⟨0x7e382f4e57, 0x5c1cc680b78f038000, 311, 0x64c9ab5387021⟩,
  ⟨0x7e382f4e4f, 0x3c1cc680b78f038000, 312, 0x63ca9b5487012⟩,
]

private theorem ok044 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 11, 52, 57]
      moves044 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node044 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 11, 52, 57] :=
  nodeCovered_of_slice ok044

private def moves045 : List LeafMove := [
  ⟨0x7e382f4e37, 0xdc1c4680b78f038000, 9419, 0xc6549a387b210⟩,
  ⟨0x7e382f4e1f, 0x7c1c4680b78f038000, 762, 0x6c4395a872b10⟩,
]

private theorem ok045 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 11, 52, 56]
      moves045 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node045 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 11, 52, 56] :=
  nodeCovered_of_slice ok045

private def moves046 : List LeafMove := [
  ⟨0x7e382f4df8, 0xe01bc680b78f038000, 9419, 0xb6549a387c210⟩,
  ⟨0x7e382f4df4, 0xd01bc680b78f038000, 9923, 0xb6549872ac310⟩,
  ⟨0x7e382f4df1, 0xc41bc680b78f038000, 9765, 0xb654987a0c231⟩,
  ⟨0x7e382f4ddc, 0x701bc680b78f038000, 3813, 0x6b4923587ac10⟩,
  ⟨0x7e382f4dd9, 0x641bc680b78f038000, 1278, 0x6b43a90587c21⟩,
  ⟨0x7e382f4dd5, 0x541bc680b78f038000, 9086, 0x46b928705ac31⟩,
  ⟨0x7e382f4dd3, 0x4c1bc680b78f038000, 4507, 0x64b910a875c32⟩,
  ⟨0x7e382f4dcd, 0x341bc680b78f038000, 6736, 0x6b9032a8754c1⟩,
  ⟨0x7e382f4dcb, 0x2c1bc680b78f038000, 10033, 0x6b10a398754c2⟩,
  ⟨0x7e382f4dc7, 0x1c1bc680b78f038000, 3042, 0xb6879210a54c3⟩,
]

private theorem ok046 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 11, 52, 55]
      moves046 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node046 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 11, 52, 55] :=
  nodeCovered_of_slice ok046

private def moves047 : List LeafMove := [
  ⟨0x7e382f4d7c, 0xf01ac680b78f038000, 6489, 0x546a23c879b01⟩,
  ⟨0x7e382f4d7a, 0xe81ac680b78f038000, 229, 0x654b9ac387102⟩,
  ⟨0x7e382f4d79, 0xe41ac680b78f038000, 2583, 0x54690c387ba21⟩,
  ⟨0x7e382f4d76, 0xd81ac680b78f038000, 1365, 0x6549cb87a2310⟩,
  ⟨0x7e382f4d75, 0xd41ac680b78f038000, 3798, 0x654a0cb298731⟩,
  ⟨0x7e382f4d73, 0xcc1ac680b78f038000, 674, 0x6549abc870312⟩,
  ⟨0x7e382f4d5e, 0x781ac680b78f038000, 250, 0x649cb5a387201⟩,
  ⟨0x7e382f4d5d, 0x741ac680b78f038000, 2068, 0x465230cb87a91⟩,
  ⟨0x7e382f4d5b, 0x6c1ac680b78f038000, 335, 0x64abc93587012⟩,
  ⟨0x7e382f4d57, 0x5c1ac680b78f038000, 4306, 0x649c87b5a2031⟩,
  ⟨0x7e382f4d4f, 0x3c1ac680b78f038000, 224, 0x654b3ac987201⟩,
]

private theorem ok047 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 11, 52, 53]
      moves047 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node047 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 11, 52, 53] :=
  nodeCovered_of_slice ok047

end IndependentCoreHeavy0005
