import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0005

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves021 : List LeafMove := [
  ⟨0x7e38666e2f, 0xbc1c44c1978f038000, 762, 0x6c35a49870b21⟩,
  ⟨0x7e38666e1f, 0x7c1c44c1978f038000, 9419, 0xc643a9587b021⟩,
]

private theorem ok021 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 25, 38, 56]
      moves021 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node021 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 25, 38, 56] :=
  nodeCovered_of_slice ok021

private def moves022 : List LeafMove := [
  ⟨0x7e38666bf8, 0xe017c4c1978f038000, 762, 0x6b35a49870c21⟩,
  ⟨0x7e38666bf2, 0xc817c4c1978f038000, 1277, 0x6b549a1387c02⟩,
  ⟨0x7e38666bf1, 0xc417c4c1978f038000, 2873, 0x6b5a408739c21⟩,
  ⟨0x7e38666bea, 0xa817c4c1978f038000, 3012, 0x6b539187a2c40⟩,
  ⟨0x7e38666be9, 0xa417c4c1978f038000, 2878, 0x6b35a08794c21⟩,
  ⟨0x7e38666be6, 0x9817c4c1978f038000, 8635, 0xb6598721a3c40⟩,
  ⟨0x7e38666be3, 0x8c17c4c1978f038000, 4518, 0x65ba109873c24⟩,
  ⟨0x7e38666bda, 0x6817c4c1978f038000, 1276, 0x6b34a91587c20⟩,
  ⟨0x7e38666bd9, 0x6417c4c1978f038000, 2872, 0x6b3a408759c21⟩,
  ⟨0x7e38666bd6, 0x5817c4c1978f038000, 4416, 0x6b4921a3875c0⟩,
  ⟨0x7e38666bd3, 0x4c17c4c1978f038000, 9280, 0x6b1a0498753c2⟩,
  ⟨0x7e38666bce, 0x3817c4c1978f038000, 4735, 0x6b3921875ac40⟩,
  ⟨0x7e38666bcb, 0x2c17c4c1978f038000, 4508, 0x63b901a875c42⟩,
  ⟨0x7e38666bc7, 0x1c17c4c1978f038000, 3041, 0xb6879210a53c4⟩,
]

private theorem ok022 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 25, 38, 47]
      moves022 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node022 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 25, 38, 47] :=
  nodeCovered_of_slice ok022

private def moves023 : List LeafMove := [
  ⟨0x7e38666bba, 0xe81744c1978f038000, 2056, 0x53619487cba20⟩,
  ⟨0x7e38666bb9, 0xe41744c1978f038000, 194, 0x635abc9487021⟩,
  ⟨0x7e38666bb6, 0xd81744c1978f038000, 2085, 0x56214387cba90⟩,
  ⟨0x7e38666bb3, 0xcc1744c1978f038000, 256, 0x659cba3487120⟩,
  ⟨0x7e38666bae, 0xb81744c1978f038000, 2067, 0x356a21cb87940⟩,
  ⟨0x7e38666bab, 0xac1744c1978f038000, 675, 0x6539cba871420⟩,
  ⟨0x7e38666ba7, 0x9c1744c1978f038000, 4307, 0x659c87ba32140⟩,
  ⟨0x7e38666b9e, 0x781744c1978f038000, 1003, 0x365214acb8790⟩,
  ⟨0x7e38666b9b, 0x6c1744c1978f038000, 335, 0x639cba5487120⟩,
  ⟨0x7e38666b97, 0x5c1744c1978f038000, 243, 0x653ba4c987210⟩,
  ⟨0x7e38666b8f, 0x3c1744c1978f038000, 4319, 0x639c87b5a2140⟩,
]

private theorem ok023 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 25, 38, 46]
      moves023 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node023 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 25, 38, 46] :=
  nodeCovered_of_slice ok023

private def moves024 : List LeafMove := [
  ⟨0x7e38666afc, 0xf015c4c1978f038000, 193, 0x635ab9c487201⟩,
  ⟨0x7e38666afa, 0xe815c4c1978f038000, 2044, 0x35641ac87b902⟩,
  ⟨0x7e38666af9, 0xe415c4c1978f038000, 2052, 0x53609487cab12⟩,
  ⟨0x7e38666af6, 0xd815c4c1978f038000, 256, 0x659bca4387120⟩,
  ⟨0x7e38666af5, 0xd415c4c1978f038000, 334, 0x65acb94387021⟩,
  ⟨0x7e38666af3, 0xcc15c4c1978f038000, 984, 0x564301987cba2⟩,
  ⟨0x7e38666aee, 0xb815c4c1978f038000, 675, 0x6539bca871420⟩,
  ⟨0x7e38666aed, 0xb415c4c1978f038000, 727, 0x653acb9870421⟩,
  ⟨0x7e38666aeb, 0xac15c4c1978f038000, 2049, 0x3560a1cb98742⟩,
  ⟨0x7e38666ae7, 0x9c15c4c1978f038000, 2682, 0x65ca987b31042⟩,
  ⟨0x7e38666ade, 0x7815c4c1978f038000, 336, 0x639cba5487120⟩,
  ⟨0x7e38666add, 0x7415c4c1978f038000, 250, 0x63abc49587021⟩,
  ⟨0x7e38666adb, 0x6c15c4c1978f038000, 2068, 0x364051bc879a2⟩,
  ⟨0x7e38666ad7, 0x5c15c4c1978f038000, 223, 0x635b49ca87012⟩,
  ⟨0x7e38666acf, 0x3c15c4c1978f038000, 2678, 0x63ca9875b1042⟩,
]

private theorem ok024 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 25, 38, 43]
      moves024 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node024 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 25, 38, 43] :=
  nodeCovered_of_slice ok024

private def moves025 : List LeafMove := [
  ⟨0x7e38666abd, 0xf41544c1978f038000, 513, 0x6c53a9487b120⟩,
  ⟨0x7e38666ab7, 0xdc1544c1978f038000, 1277, 0x6c539a1487b02⟩,
  ⟨0x7e38666aaf, 0xbc1544c1978f038000, 3012, 0x6c539187a2b40⟩,
  ⟨0x7e38666a9f, 0x7c1544c1978f038000, 1278, 0x6c359a1487b02⟩,
]

private theorem ok025 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 25, 38, 42]
      moves025 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node025 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 25, 38, 42] :=
  nodeCovered_of_slice ok025

private def moves026 : List LeafMove := [
  ⟨0x7e38666a7e, 0xf814c4c1978f038000, 512, 0x6c53a9487b021⟩,
  ⟨0x7e38666a77, 0xdc14c4c1978f038000, 2873, 0x6c5a308749b21⟩,
  ⟨0x7e38666a6f, 0xbc14c4c1978f038000, 2878, 0x6c35a08794b21⟩,
  ⟨0x7e38666a5f, 0x7c14c4c1978f038000, 3813, 0x6c3a054879b21⟩,
]

private theorem ok026 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 25, 38, 41]
      moves026 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node026 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 25, 38, 41] :=
  nodeCovered_of_slice ok026

private def moves027 : List LeafMove := [
  ⟨0x7e386669fa, 0xe813c4c1978f038000, 312, 0x65b9ac4387120⟩,
  ⟨0x7e386669f9, 0xe413c4c1978f038000, 329, 0x65ba43c987021⟩,
  ⟨0x7e386669ee, 0xb813c4c1978f038000, 4307, 0x659b87ca32140⟩,
  ⟨0x7e386669eb, 0xac13c4c1978f038000, 2682, 0x65ba987c31042⟩,
  ⟨0x7e386669e7, 0x9c13c4c1978f038000, 7397, 0x569870a2cb143⟩,
  ⟨0x7e386669de, 0x7813c4c1978f038000, 206, 0x643ca5b987210⟩,
  ⟨0x7e386669db, 0x6c13c4c1978f038000, 224, 0x643c59ba87012⟩,
  ⟨0x7e386669cf, 0x3c13c4c1978f038000, 949, 0x6c5ba39210874⟩,
]

private theorem ok027 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 25, 38, 39]
      moves027 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node027 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 25, 38, 39] :=
  nodeCovered_of_slice ok027

private def moves028 : List LeafMove := [
  ⟨0x7e386669be, 0xf81344c1978f038000, 4310, 0x6c5a8743921b0⟩,
  ⟨0x7e386669bb, 0xec1344c1978f038000, 2379, 0x6c5a914387b20⟩,
  ⟨0x7e386669af, 0xbc1344c1978f038000, 8635, 0xc6598721a3b40⟩,
  ⟨0x7e3866699f, 0x7c1344c1978f038000, 10033, 0x6c2195a8743b0⟩,
]

private theorem ok028 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 25, 38, 38]
      moves028 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node028 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 25, 38, 38] :=
  nodeCovered_of_slice ok028

end IndependentCoreHeavy0005
