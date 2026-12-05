import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0005

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves029 : List LeafMove := [
  ⟨0x7e386668fe, 0xf811c4c1978f038000, 2376, 0x6c59a14387b02⟩,
  ⟨0x7e386668fd, 0xf411c4c1978f038000, 3741, 0x6c5a094387b12⟩,
  ⟨0x7e386668fb, 0xec11c4c1978f038000, 9081, 0xc659a438710b2⟩,
  ⟨0x7e386668ef, 0xbc11c4c1978f038000, 4518, 0x65ca109873b24⟩,
  ⟨0x7e386668df, 0x7c11c4c1978f038000, 6736, 0x6ca15098743b2⟩,
]

private theorem ok029 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 25, 38, 35]
      moves029 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node029 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 25, 38, 35] :=
  nodeCovered_of_slice ok029

private def moves030 : List LeafMove := [
  ⟨0x7e386667f8, 0xe00fc4c1978f038000, 9419, 0xb643a9587c021⟩,
  ⟨0x7e386667ea, 0xa80fc4c1978f038000, 1278, 0x6b359a1487c02⟩,
  ⟨0x7e386667e9, 0xa40fc4c1978f038000, 3813, 0x6b3a054879c21⟩,
  ⟨0x7e386667e6, 0x980fc4c1978f038000, 10033, 0x6b2195a8743c0⟩,
  ⟨0x7e386667e3, 0x8c0fc4c1978f038000, 6736, 0x6ba15098743c2⟩,
  ⟨0x7e386667da, 0x680fc4c1978f038000, 9765, 0xb643a8791c052⟩,
  ⟨0x7e386667d9, 0x640fc4c1978f038000, 9923, 0xb643a8709c521⟩,
  ⟨0x7e386667ce, 0x380fc4c1978f038000, 4507, 0x63ba219874c50⟩,
  ⟨0x7e386667cb, 0x2c0fc4c1978f038000, 9086, 0x36ba087149c52⟩,
  ⟨0x7e386667c7, 0x1c0fc4c1978f038000, 3042, 0xb687a021943c5⟩,
]

private theorem ok030 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 25, 38, 31]
      moves030 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node030 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 25, 38, 31] :=
  nodeCovered_of_slice ok030

private def moves031 : List LeafMove := [
  ⟨0x7e386667ba, 0xe80f44c1978f038000, 4134, 0x43619587cba20⟩,
  ⟨0x7e386667b9, 0xe40f44c1978f038000, 228, 0x643ba9c587021⟩,
  ⟨0x7e386667ae, 0xb80f44c1978f038000, 1003, 0x365214abc8790⟩,
  ⟨0x7e386667ab, 0xac0f44c1978f038000, 336, 0x639bca5487120⟩,
  ⟨0x7e386667a7, 0x9c0f44c1978f038000, 206, 0x643ba5c987210⟩,
  ⟨0x7e3866679e, 0x780f44c1978f038000, 3287, 0x436219cb87a50⟩,
  ⟨0x7e3866679b, 0x6c0f44c1978f038000, 674, 0x643a9cb871520⟩,
  ⟨0x7e3866678f, 0x3c0f44c1978f038000, 2681, 0x63c9a874b2150⟩,
]

private theorem ok031 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 25, 38, 30]
      moves031 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node031 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 25, 38, 30] :=
  nodeCovered_of_slice ok031

private def moves032 : List LeafMove := [
  ⟨0x7e386666fc, 0xf00dc4c1978f038000, 229, 0x643ba9c587210⟩,
  ⟨0x7e386666fa, 0xe80dc4c1978f038000, 2583, 0x436a1c587b902⟩,
  ⟨0x7e386666f9, 0xe40dc4c1978f038000, 6489, 0x436905c87ab12⟩,
  ⟨0x7e386666ee, 0xb80dc4c1978f038000, 335, 0x639bca5487120⟩,
  ⟨0x7e386666ed, 0xb40dc4c1978f038000, 250, 0x63acb49587012⟩,
  ⟨0x7e386666eb, 0xac0dc4c1978f038000, 2068, 0x364051cb879a2⟩,
  ⟨0x7e386666e7, 0x9c0dc4c1978f038000, 224, 0x643b59ca87012⟩,
  ⟨0x7e386666de, 0x780dc4c1978f038000, 674, 0x643a9bc871520⟩,
  ⟨0x7e386666dd, 0x740dc4c1978f038000, 1365, 0x643acb8790521⟩,
  ⟨0x7e386666db, 0x6c0dc4c1978f038000, 3798, 0x64391cb0a8752⟩,
  ⟨0x7e386666cf, 0x3c0dc4c1978f038000, 4306, 0x63ac87b490152⟩,
]

private theorem ok032 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 25, 38, 27]
      moves032 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node032 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 25, 38, 27] :=
  nodeCovered_of_slice ok032

private def moves033 : List LeafMove := [
  ⟨0x7e386666bd, 0xf40d44c1978f038000, 511, 0x6c43a9587b120⟩,
  ⟨0x7e386666af, 0xbc0d44c1978f038000, 1276, 0x6c34a91587b20⟩,
  ⟨0x7e3866669f, 0x7c0d44c1978f038000, 9765, 0xc643a8791b052⟩,
]

private theorem ok033 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 25, 38, 26]
      moves033 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node033 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 25, 38, 26] :=
  nodeCovered_of_slice ok033

private def moves034 : List LeafMove := [
  ⟨0x7e3866667e, 0xf80cc4c1978f038000, 510, 0x6c43a9587b021⟩,
  ⟨0x7e3866666f, 0xbc0cc4c1978f038000, 2872, 0x6c3a408759b21⟩,
  ⟨0x7e3866665f, 0x7c0cc4c1978f038000, 9923, 0xc643a8709b521⟩,
]

private theorem ok034 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 25, 38, 25]
      moves034 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node034 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 25, 38, 25] :=
  nodeCovered_of_slice ok034

private def moves035 : List LeafMove := [
  ⟨0x7e386663fa, 0xe807c4c1978f038000, 311, 0x63ba9c4587102⟩,
  ⟨0x7e386663f9, 0xe407c4c1978f038000, 289, 0x63ba45c987021⟩,
  ⟨0x7e386663f6, 0xd807c4c1978f038000, 243, 0x654ca3b987210⟩,
  ⟨0x7e386663f3, 0xcc07c4c1978f038000, 223, 0x645c39ba87012⟩,
  ⟨0x7e386663ee, 0xb807c4c1978f038000, 4319, 0x639b87c5a2140⟩,
  ⟨0x7e386663eb, 0xac07c4c1978f038000, 2678, 0x63ba9875c1042⟩,
  ⟨0x7e386663e7, 0x9c07c4c1978f038000, 949, 0x6b5ca39210874⟩,
  ⟨0x7e386663de, 0x7807c4c1978f038000, 2681, 0x63b9a874c2150⟩,
  ⟨0x7e386663db, 0x6c07c4c1978f038000, 4306, 0x63ab87c490152⟩,
  ⟨0x7e386663d7, 0x5c07c4c1978f038000, 994, 0x6cb439a021875⟩,
  ⟨0x7e386663cf, 0x3c07c4c1978f038000, 10419, 0x3687a9021cb45⟩,
]

private theorem ok035 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 25, 38, 15]
      moves035 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node035 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 25, 38, 15] :=
  nodeCovered_of_slice ok035

private def moves036 : List LeafMove := [
  ⟨0x7e386663be, 0xf80744c1978f038000, 2675, 0x6c3a4875921b0⟩,
  ⟨0x7e386663bb, 0xec0744c1978f038000, 2377, 0x6c3a914587b20⟩,
  ⟨0x7e386663b7, 0xdc0744c1978f038000, 4416, 0x6c3921a4875b0⟩,
  ⟨0x7e386663af, 0xbc0744c1978f038000, 4735, 0x6c3921875ab40⟩,
  ⟨0x7e3866639f, 0x7c0744c1978f038000, 4507, 0x63ca219874b50⟩,
]

private theorem ok036 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 25, 38, 14]
      moves036 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node036 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 25, 38, 14] :=
  nodeCovered_of_slice ok036

end IndependentCoreHeavy0005
