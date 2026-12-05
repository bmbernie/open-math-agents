import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0004

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves065 : List LeafMove := [
  ⟨0x7e07e19e2f, 0xbc1c0327887f038000, 8555, 0xc63784059ba21⟩,
]

private theorem ok065 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 25, 56]
      moves065 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node065 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 25, 56] :=
  nodeCovered_of_slice ok065

private def moves066 : List LeafMove := [
  ⟨0x7e07e19bf8, 0xe0178327887f038000, 8555, 0xb63784059ca21⟩,
  ⟨0x7e07e19bf2, 0xc8178327887f038000, 4792, 0xb6745310892ca⟩,
  ⟨0x7e07e19bf1, 0xc4178327887f038000, 11388, 0xb06784539ca21⟩,
  ⟨0x7e07e19bea, 0xa8178327887f038000, 9773, 0x36b7851094a2c⟩,
  ⟨0x7e07e19be6, 0x98178327887f038000, 8274, 0x7b69021358a4c⟩,
  ⟨0x7e07e19be3, 0x8c178327887f038000, 9775, 0x7b6915384a2c⟩,
  ⟨0x7e07e19bda, 0x68178327887f038000, 11418, 0xb3674810952ca⟩,
  ⟨0x7e07e19bd6, 0x58178327887f038000, 4794, 0xb7643021985ca⟩,
  ⟨0x7e07e19bd3, 0x4c178327887f038000, 11422, 0xb0674831952ac⟩,
  ⟨0x7e07e19bce, 0x38178327887f038000, 12019, 0x73b692108a4c5⟩,
  ⟨0x7e07e19bc7, 0x1c178327887f038000, 5945, 0x70b692138a4c5⟩,
]

private theorem ok066 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 25, 47]
      moves066 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node066 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 25, 47] :=
  nodeCovered_of_slice ok066

private def moves067 : List LeafMove := [
  ⟨0x7e07e19bba, 0xe8170327887f038000, 7958, 0x6378b4c591a02⟩,
  ⟨0x7e07e19bb9, 0xe4170327887f038000, 8463, 0x6378b405c9a21⟩,
  ⟨0x7e07e19bb6, 0xd8170327887f038000, 11044, 0x67843cb5921a0⟩,
  ⟨0x7e07e19bb3, 0xcc170327887f038000, 11336, 0x67b43805c91a2⟩,
  ⟨0x7e07e19bae, 0xb8170327887f038000, 11903, 0x67389521cba40⟩,
  ⟨0x7e07e19bab, 0xac170327887f038000, 12714, 0x73690b8c15a42⟩,
  ⟨0x7e07e19ba7, 0x9c170327887f038000, 11852, 0x76903cb2185a4⟩,
  ⟨0x7e07e19b9e, 0x78170327887f038000, 8525, 0x63784b9c21a05⟩,
  ⟨0x7e07e19b9b, 0x6c170327887f038000, 11669, 0x673b8940c1a52⟩,
  ⟨0x7e07e19b97, 0x5c170327887f038000, 11694, 0x76b904321c8a5⟩,
  ⟨0x7e07e19b8f, 0x3c170327887f038000, 12270, 0x7369b0c218a45⟩,
]

private theorem ok067 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 25, 46]
      moves067 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node067 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 25, 46] :=
  nodeCovered_of_slice ok067

private def moves068 : List LeafMove := [
  ⟨0x7e07e19afc, 0xf0158327887f038000, 8086, 0x63784cb059a21⟩,
  ⟨0x7e07e19afa, 0xe8158327887f038000, 11354, 0x673bc895140a2⟩,
  ⟨0x7e07e19af6, 0xd8158327887f038000, 11336, 0x67c34805b91a2⟩,
  ⟨0x7e07e19af5, 0xd4158327887f038000, 12256, 0x607843cb59a21⟩,
  ⟨0x7e07e19af3, 0xcc158327887f038000, 11277, 0x7609cb15843a2⟩,
  ⟨0x7e07e19aee, 0xb8158327887f038000, 12714, 0x73690c8b15a42⟩,
  ⟨0x7e07e19aed, 0xb4158327887f038000, 9925, 0x63078cb954a21⟩,
  ⟨0x7e07e19ae7, 0x9c158327887f038000, 9304, 0x70693c8b15a42⟩,
  ⟨0x7e07e19ade, 0x78158327887f038000, 12934, 0x736940cb81a52⟩,
  ⟨0x7e07e19add, 0x74158327887f038000, 9684, 0x63078b4c95a21⟩,
  ⟨0x7e07e19ad7, 0x5c158327887f038000, 9365, 0x706934cb81a52⟩,
  ⟨0x7e07e19acf, 0x3c158327887f038000, 9962, 0x70369bc81a425⟩,
]

private theorem ok068 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 25, 43]
      moves068 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node068 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 25, 43] :=
  nodeCovered_of_slice ok068

private def moves069 : List LeafMove := [
  ⟨0x7e07e19abe, 0xf8150327887f038000, 5946, 0x63c784519a0b2⟩,
  ⟨0x7e07e19abd, 0xf4150327887f038000, 5946, 0x63c785409b1a2⟩,
  ⟨0x7e07e19ab7, 0xdc150327887f038000, 4792, 0xc6735410892ba⟩,
  ⟨0x7e07e19aaf, 0xbc150327887f038000, 9773, 0x36c7851094a2b⟩,
  ⟨0x7e07e19a9f, 0x7c150327887f038000, 9773, 0x36c7840195b2a⟩,
]

private theorem ok069 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 25, 42]
      moves069 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node069 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 25, 42] :=
  nodeCovered_of_slice ok069

private def moves070 : List LeafMove := [
  ⟨0x7e07e19a7e, 0xf8148327887f038000, 8556, 0xc63780549ba21⟩,
  ⟨0x7e07e19a77, 0xdc148327887f038000, 11388, 0xc06783549ba21⟩,
]

private theorem ok070 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 25, 41]
      moves070 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node070 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 25, 41] :=
  nodeCovered_of_slice ok070

private def moves071 : List LeafMove := [
  ⟨0x7e07e199fa, 0xe8138327887f038000, 11339, 0x6743b80c591a2⟩,
  ⟨0x7e07e199f9, 0xe4138327887f038000, 12266, 0x607b843c59a21⟩,
  ⟨0x7e07e199ee, 0xb8138327887f038000, 11852, 0x76903bc2185a4⟩,
  ⟨0x7e07e199eb, 0xac138327887f038000, 9304, 0x70693b8c15a42⟩,
  ⟨0x7e07e199e7, 0x9c138327887f038000, 7962, 0x7069cb2185a43⟩,
  ⟨0x7e07e199de, 0x78138327887f038000, 11695, 0x769b043c218a5⟩,
  ⟨0x7e07e199db, 0x6c138327887f038000, 11761, 0x760b9843c1a25⟩,
  ⟨0x7e07e199cf, 0x3c138327887f038000, 8912, 0x7069b3c218a45⟩,
]

private theorem ok071 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 25, 39]
      moves071 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node071 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 25, 39] :=
  nodeCovered_of_slice ok071

private def moves072 : List LeafMove := [
  ⟨0x7e07e199be, 0xf8130327887f038000, 8275, 0x6c78435219a0b⟩,
  ⟨0x7e07e199bb, 0xec130327887f038000, 8274, 0x6c78543109b2a⟩,
  ⟨0x7e07e199af, 0xbc130327887f038000, 8274, 0x7c69021358a4b⟩,
  ⟨0x7e07e1999f, 0x7c130327887f038000, 8275, 0x7c69210438b5a⟩,
]

private theorem ok072 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 25, 38]
      moves072 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node072 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 25, 38] :=
  nodeCovered_of_slice ok072

end IndependentCoreHeavy0004
