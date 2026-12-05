import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0005

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves048 : List LeafMove := [
  ⟨0x7e382f4d3b, 0xec1a4680b78f038000, 510, 0x6c549a387b210⟩,
  ⟨0x7e382f4d37, 0xdc1a4680b78f038000, 9923, 0xc6549872ab310⟩,
  ⟨0x7e382f4d1f, 0x7c1a4680b78f038000, 2872, 0x6c4952873ab10⟩,
]

private theorem ok048 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 11, 52, 52]
      moves048 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node048 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 11, 52, 52] :=
  nodeCovered_of_slice ok048

private def moves049 : List LeafMove := [
  ⟨0x7e382f4cfc, 0xf019c680b78f038000, 228, 0x654b9ac387210⟩,
  ⟨0x7e382f4cf9, 0xe419c680b78f038000, 4134, 0x5460a387cb912⟩,
  ⟨0x7e382f4cf5, 0xd419c680b78f038000, 674, 0x6549acb870312⟩,
  ⟨0x7e382f4cf3, 0xcc19c680b78f038000, 3287, 0x54610acb87932⟩,
  ⟨0x7e382f4cdd, 0x7419c680b78f038000, 336, 0x64abc93587012⟩,
  ⟨0x7e382f4cdb, 0x6c19c680b78f038000, 1003, 0x4631059bc87a2⟩,
  ⟨0x7e382f4cd7, 0x5c19c680b78f038000, 2681, 0x64ca9875b1032⟩,
  ⟨0x7e382f4ccf, 0x3c19c680b78f038000, 206, 0x654b93ca87102⟩,
]

private theorem ok049 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 11, 52, 51]
      moves049 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node049 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 11, 52, 51] :=
  nodeCovered_of_slice ok049

private def moves050 : List LeafMove := [
  ⟨0x7e382f4c7e, 0xf818c680b78f038000, 511, 0x6c549a387b012⟩,
  ⟨0x7e382f4c77, 0xdc18c680b78f038000, 9765, 0xc654987a0b231⟩,
  ⟨0x7e382f4c5f, 0x7c18c680b78f038000, 1276, 0x6c459a0387b12⟩,
]

private theorem ok050 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 11, 52, 49]
      moves050 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node050 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 11, 52, 49] :=
  nodeCovered_of_slice ok050

private def moves051 : List LeafMove := [
  ⟨0x7e382f47f8, 0xe00fc680b78f038000, 762, 0x6b4395a872c10⟩,
  ⟨0x7e382f47f4, 0xd00fc680b78f038000, 2872, 0x6b4952873ac10⟩,
  ⟨0x7e382f47f1, 0xc40fc680b78f038000, 1276, 0x6b459a0387c12⟩,
  ⟨0x7e382f47ec, 0xb00fc680b78f038000, 2873, 0x6b3952874ac10⟩,
  ⟨0x7e382f47e9, 0xa40fc680b78f038000, 1277, 0x6b35a90487c21⟩,
  ⟨0x7e382f47e5, 0x940fc680b78f038000, 9280, 0x6b0925a8734c1⟩,
  ⟨0x7e382f47e3, 0x8c0fc680b78f038000, 4416, 0x6b5a1094873c2⟩,
  ⟨0x7e382f47dc, 0x700fc680b78f038000, 2878, 0x6b439287a5c10⟩,
  ⟨0x7e382f47d9, 0x640fc680b78f038000, 3012, 0x6b34a08791c52⟩,
  ⟨0x7e382f47d5, 0x540fc680b78f038000, 4508, 0x64ba209873c51⟩,
  ⟨0x7e382f47d3, 0x4c0fc680b78f038000, 4735, 0x6b4a108739c52⟩,
  ⟨0x7e382f47cd, 0x340fc680b78f038000, 4518, 0x63b902a874c15⟩,
  ⟨0x7e382f47cb, 0x2c0fc680b78f038000, 8635, 0xb63a871094c52⟩,
  ⟨0x7e382f47c7, 0x1c0fc680b78f038000, 3041, 0xb687a102934c5⟩,
]

private theorem ok051 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 11, 52, 31]
      moves051 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node051 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 11, 52, 31] :=
  nodeCovered_of_slice ok051

private def moves052 : List LeafMove := [
  ⟨0x7e382f477c, 0xf00ec680b78f038000, 2052, 0x3462a587c9b01⟩,
  ⟨0x7e382f477a, 0xe80ec680b78f038000, 193, 0x6439bac587120⟩,
  ⟨0x7e382f4779, 0xe40ec680b78f038000, 2044, 0x436509c87ba21⟩,
  ⟨0x7e382f4776, 0xd80ec680b78f038000, 250, 0x649bc5a387210⟩,
  ⟨0x7e382f4775, 0xd40ec680b78f038000, 2068, 0x465230bc87a91⟩,
  ⟨0x7e382f4773, 0xcc0ec680b78f038000, 336, 0x64acb93587012⟩,
  ⟨0x7e382f476e, 0xb80ec680b78f038000, 334, 0x639cba5487210⟩,
  ⟨0x7e382f476d, 0xb40ec680b78f038000, 984, 0x365420a87cb91⟩,
  ⟨0x7e382f476b, 0xac0ec680b78f038000, 256, 0x63abc95487012⟩,
  ⟨0x7e382f4767, 0x9c0ec680b78f038000, 223, 0x643b5ac987201⟩,
  ⟨0x7e382f475e, 0x780ec680b78f038000, 727, 0x6349cba872510⟩,
  ⟨0x7e382f475d, 0x740ec680b78f038000, 2049, 0x436290cba8751⟩,
  ⟨0x7e382f475b, 0x6c0ec680b78f038000, 675, 0x634abc9870512⟩,
  ⟨0x7e382f4757, 0x5c0ec680b78f038000, 2678, 0x64c9a873b0251⟩,
  ⟨0x7e382f474f, 0x3c0ec680b78f038000, 2682, 0x63c9a87b40251⟩,
]

private theorem ok052 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 11, 52, 29]
      moves052 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node052 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 11, 52, 29] :=
  nodeCovered_of_slice ok052

private def moves053 : List LeafMove := [
  ⟨0x7e382f473b, 0xec0e4680b78f038000, 512, 0x6c349a587b210⟩,
  ⟨0x7e382f4737, 0xdc0e4680b78f038000, 3813, 0x6c4923587ab10⟩,
  ⟨0x7e382f472f, 0xbc0e4680b78f038000, 2873, 0x6c3942875ab10⟩,
  ⟨0x7e382f471f, 0x7c0e4680b78f038000, 2878, 0x6c439287a5b10⟩,
]

private theorem ok053 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 11, 52, 28]
      moves053 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node053 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 11, 52, 28] :=
  nodeCovered_of_slice ok053

private def moves054 : List LeafMove := [
  ⟨0x7e382f46fc, 0xf00dc680b78f038000, 194, 0x6439bca587210⟩,
  ⟨0x7e382f46f9, 0xe40dc680b78f038000, 2056, 0x3460a587cb912⟩,
  ⟨0x7e382f46f5, 0xd40dc680b78f038000, 335, 0x64acb93587012⟩,
  ⟨0x7e382f46f3, 0xcc0dc680b78f038000, 1003, 0x4631059cb87a2⟩,
  ⟨0x7e382f46ed, 0xb40dc680b78f038000, 256, 0x63acb94587012⟩,
  ⟨0x7e382f46eb, 0xac0dc680b78f038000, 2085, 0x36105487cb9a2⟩,
  ⟨0x7e382f46e7, 0x9c0dc680b78f038000, 243, 0x634b95ca87102⟩,
  ⟨0x7e382f46dd, 0x740dc680b78f038000, 675, 0x634acb9870512⟩,
  ⟨0x7e382f46db, 0x6c0dc680b78f038000, 2067, 0x436910cb87a52⟩,
  ⟨0x7e382f46d7, 0x5c0dc680b78f038000, 4319, 0x64ac87b391052⟩,
  ⟨0x7e382f46cf, 0x3c0dc680b78f038000, 4307, 0x63ac87b941052⟩,
]

private theorem ok054 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 11, 52, 27]
      moves054 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node054 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 11, 52, 27] :=
  nodeCovered_of_slice ok054

private def moves055 : List LeafMove := [
  ⟨0x7e382f467e, 0xf80cc680b78f038000, 513, 0x6c349a587b012⟩,
  ⟨0x7e382f4677, 0xdc0cc680b78f038000, 1278, 0x6c43a90587b21⟩,
  ⟨0x7e382f466f, 0xbc0cc680b78f038000, 1277, 0x6c34a90587b21⟩,
  ⟨0x7e382f465f, 0x7c0cc680b78f038000, 3012, 0x6c34a08791b52⟩,
]

private theorem ok055 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 11, 52, 25]
      moves055 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node055 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 11, 52, 25] :=
  nodeCovered_of_slice ok055

end IndependentCoreHeavy0005
