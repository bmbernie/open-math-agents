import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0004

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves019 : List LeafMove := [
  ⟨0x7e07e3966e, 0xb80c8727887f038000, 8463, 0x6378c405a9b21⟩,
  ⟨0x7e07e39667, 0x9c0c8727887f038000, 12266, 0x607c843a59b21⟩,
  ⟨0x7e07e3965e, 0x780c8727887f038000, 5865, 0x6437c8a90b521⟩,
  ⟨0x7e07e3964f, 0x3c0c8727887f038000, 9683, 0x63078c4a95b21⟩,
]

private theorem ok019 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 57, 25]
      moves019 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node019 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 57, 25] :=
  nodeCovered_of_slice ok019

private def moves020 : List LeafMove := [
  ⟨0x7e07e393f8, 0xe0078727887f038000, 7974, 0x637b854a90c21⟩,
  ⟨0x7e07e393f2, 0xc8078727887f038000, 11339, 0x6754b81a390c2⟩,
  ⟨0x7e07e393f1, 0xc4078727887f038000, 12266, 0x607b854a39c21⟩,
  ⟨0x7e07e393da, 0x68078727887f038000, 12935, 0x736941ab80c52⟩,
  ⟨0x7e07e393d9, 0x64078727887f038000, 9683, 0x63078b4a95c21⟩,
  ⟨0x7e07e393d6, 0x58078727887f038000, 11339, 0x7621a94b083c5⟩,
  ⟨0x7e07e393d3, 0x4c078727887f038000, 12935, 0x607814ba93c25⟩,
  ⟨0x7e07e393ce, 0x38078727887f038000, 12266, 0x736a921b08c54⟩,
  ⟨0x7e07e393cb, 0x2c078727887f038000, 9683, 0x70369a1b82c54⟩,
  ⟨0x7e07e393c7, 0x1c078727887f038000, 7974, 0x706a921b83c54⟩,
]

private theorem ok020 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 57, 15]
      moves020 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node020 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 57, 15] :=
  nodeCovered_of_slice ok020

private def moves021 : List LeafMove := [
  ⟨0x7e07e393ba, 0xe8070727887f038000, 8912, 0x6378a1c549b20⟩,
  ⟨0x7e07e393b9, 0xe4070727887f038000, 7962, 0x6378ca5490b21⟩,
  ⟨0x7e07e393b6, 0xd8070727887f038000, 11695, 0x678a321c549b0⟩,
  ⟨0x7e07e393b3, 0xcc070727887f038000, 11852, 0x67831ac5490b2⟩,
  ⟨0x7e07e3939e, 0x78070727887f038000, 11761, 0x673a8921c4b50⟩,
  ⟨0x7e07e3939b, 0x6c070727887f038000, 9304, 0x63781a9c40b25⟩,
  ⟨0x7e07e39397, 0x5c070727887f038000, 11339, 0x7621a93c084b5⟩,
  ⟨0x7e07e3938f, 0x3c070727887f038000, 12266, 0x736a921c08b54⟩,
]

private theorem ok021 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 57, 14]
      moves021 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node021 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 57, 14] :=
  nodeCovered_of_slice ok021

private def moves022 : List LeafMove := [
  ⟨0x7e07e392fc, 0xf0058727887f038000, 8912, 0x6378c0a549b12⟩,
  ⟨0x7e07e392fa, 0xe8058727887f038000, 11038, 0x6738ca54910b2⟩,
  ⟨0x7e07e392f6, 0xd8058727887f038000, 11694, 0x67c830154a9b2⟩,
  ⟨0x7e07e392f5, 0xd4058727887f038000, 12270, 0x6078c3a549b12⟩,
  ⟨0x7e07e392f3, 0xcc058727887f038000, 11450, 0x7609ac85413b2⟩,
  ⟨0x7e07e392de, 0x78058727887f038000, 9365, 0x637810ac94b25⟩,
  ⟨0x7e07e392dd, 0x74058727887f038000, 9962, 0x63078ca94b152⟩,
  ⟨0x7e07e392d7, 0x5c058727887f038000, 12935, 0x607813ca94b25⟩,
  ⟨0x7e07e392cf, 0x3c058727887f038000, 9683, 0x70369a1c82b54⟩,
]

private theorem ok022 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 57, 11]
      moves022 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node022 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 57, 11] :=
  nodeCovered_of_slice ok022

private def moves023 : List LeafMove := [
  ⟨0x7e07e391fa, 0xe8038727887f038000, 12133, 0x67810ca5439b2⟩,
  ⟨0x7e07e391f9, 0xe4038727887f038000, 12274, 0x6078ca5439b21⟩,
  ⟨0x7e07e391de, 0x78038727887f038000, 11024, 0x769a021c843b5⟩,
  ⟨0x7e07e391db, 0x6c038727887f038000, 11904, 0x67189ac432b5⟩,
  ⟨0x7e07e391cf, 0x3c038727887f038000, 7974, 0x706a921c83b54⟩,
]

private theorem ok023 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 57, 7]
      moves023 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node023 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 57, 7] :=
  nodeCovered_of_slice ok023

private def moves025 : List LeafMove := [
  ⟨0x7e07e38ecd, 0x341d8707887f038000, 5945, 0x63b785409c2a1⟩,
  ⟨0x7e07e38ec7, 0x1c1d8707887f038000, 8273, 0x6b78543109c2a⟩,
]

private theorem ok025 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 56, 59]
      moves025 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node025 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 56, 59] :=
  nodeCovered_of_slice ok025

private def moves026 : List LeafMove := [
  ⟨0x7e07e38e5e, 0x781c8707887f038000, 5411, 0x64378cb59a210⟩,
  ⟨0x7e07e38e4f, 0x3c1c8707887f038000, 7974, 0x637c854b90a21⟩,
]

private theorem ok026 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 56, 57]
      moves026 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node026 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 56, 57] :=
  nodeCovered_of_slice ok026

private def moves027 : List LeafMove := [
]

private theorem ok027 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 56, 56]
      moves027 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node027 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 56, 56] :=
  nodeCovered_of_slice ok027

private def moves028 : List LeafMove := [
  ⟨0x7e07e387e9, 0xa40f8707887f038000, 8555, 0xb63785049ac21⟩,
  ⟨0x7e07e387e3, 0x8c0f8707887f038000, 4793, 0xb6754310892ac⟩,
  ⟨0x7e07e387cb, 0x2c0f8707887f038000, 9774, 0x36b7841095a2c⟩,
  ⟨0x7e07e387c7, 0x1c0f8707887f038000, 8273, 0x7b69210438a5c⟩,
]

private theorem ok028 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 56, 31]
      moves028 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node028 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 56, 31] :=
  nodeCovered_of_slice ok028

private def moves029 : List LeafMove := [
  ⟨0x7e07e386fc, 0xf00d8707887f038000, 5411, 0x64378bc59a102⟩,
  ⟨0x7e07e386ed, 0xb40d8707887f038000, 7961, 0x6378cb5409a21⟩,
  ⟨0x7e07e386eb, 0xac0d8707887f038000, 12383, 0x7639cb10854a2⟩,
  ⟨0x7e07e386e7, 0x9c0d8707887f038000, 11024, 0x678c543b910a2⟩,
  ⟨0x7e07e386dd, 0x740d8707887f038000, 5852, 0x64378cb90a521⟩,
  ⟨0x7e07e386cf, 0x3c0d8707887f038000, 11904, 0x376498cb105a2⟩,
]

private theorem ok029 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 56, 27]
      moves029 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node029 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 56, 27] :=
  nodeCovered_of_slice ok029

private def moves030 : List LeafMove := [
  ⟨0x7e07e3866f, 0xbc0c8707887f038000, 8555, 0xc63784059ab21⟩,
]

private theorem ok030 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 56, 25]
      moves030 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node030 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 56, 25] :=
  nodeCovered_of_slice ok030

private def moves031 : List LeafMove := [
  ⟨0x7e07e383f9, 0xe4078707887f038000, 7974, 0x637b854c90a21⟩,
  ⟨0x7e07e383f3, 0xcc078707887f038000, 11024, 0x678b354c910a2⟩,
  ⟨0x7e07e383db, 0x6c078707887f038000, 11904, 0x376498bc105a2⟩,
  ⟨0x7e07e383d7, 0x5c078707887f038000, 12133, 0x76943cb2108a5⟩,
  ⟨0x7e07e383cf, 0x3c078707887f038000, 12274, 0x7369cb2108a54⟩,
]

private theorem ok031 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 56, 15]
      moves031 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node031 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 56, 15] :=
  nodeCovered_of_slice ok031

private def moves032 : List LeafMove := [
  ⟨0x7e07e382fd, 0xf4058707887f038000, 5945, 0x63c785409b1a2⟩,
  ⟨0x7e07e382f7, 0xdc058707887f038000, 4793, 0xc6735410892ab⟩,
  ⟨0x7e07e382df, 0x7c058707887f038000, 9774, 0x36c7841095a2b⟩,
]

private theorem ok032 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 56, 11]
      moves032 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node032 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 56, 11] :=
  nodeCovered_of_slice ok032

private def moves033 : List LeafMove := [
  ⟨0x7e07e381fb, 0xec038707887f038000, 8273, 0x6c78543109b2a⟩,
  ⟨0x7e07e381df, 0x7c038707887f038000, 8273, 0x7c69210438a5b⟩,
]

private theorem ok033 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 56, 7]
      moves033 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node033 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 56, 7] :=
  nodeCovered_of_slice ok033

end IndependentCoreHeavy0004
