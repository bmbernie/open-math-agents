import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0005

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves056 : List LeafMove := [
  ⟨0x7e382f45fc, 0xf00bc680b78f038000, 289, 0x64b953ca87210⟩,
  ⟨0x7e382f45f9, 0xe40bc680b78f038000, 311, 0x64b9ac5387021⟩,
  ⟨0x7e382f45f5, 0xd40bc680b78f038000, 4306, 0x649b87c5a2031⟩,
  ⟨0x7e382f45f3, 0xcc0bc680b78f038000, 2681, 0x64ba9875c1032⟩,
  ⟨0x7e382f45ed, 0xb40bc680b78f038000, 223, 0x653c4ab987201⟩,
  ⟨0x7e382f45eb, 0xac0bc680b78f038000, 243, 0x635c94ba87102⟩,
  ⟨0x7e382f45e7, 0x9c0bc680b78f038000, 994, 0x6cb54a9210873⟩,
  ⟨0x7e382f45dd, 0x740bc680b78f038000, 2678, 0x64b9a873c0251⟩,
  ⟨0x7e382f45db, 0x6c0bc680b78f038000, 4319, 0x64ab87c391052⟩,
  ⟨0x7e382f45d7, 0x5c0bc680b78f038000, 10419, 0x46879a210cb53⟩,
  ⟨0x7e382f45cf, 0x3c0bc680b78f038000, 949, 0x6b3c94a102875⟩,
]

private theorem ok056 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 11, 52, 23]
      moves056 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node056 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 11, 52, 23] :=
  nodeCovered_of_slice ok056

private def moves057 : List LeafMove := [
  ⟨0x7e382f457e, 0xf80ac680b78f038000, 3739, 0x6c492a3587b01⟩,
  ⟨0x7e382f457d, 0xf40ac680b78f038000, 9082, 0xc64a9358702b1⟩,
  ⟨0x7e382f457b, 0xec0ac680b78f038000, 2378, 0x6c4a903587b21⟩,
  ⟨0x7e382f4577, 0xdc0ac680b78f038000, 9086, 0x46c928705ab31⟩,
  ⟨0x7e382f456f, 0xbc0ac680b78f038000, 9280, 0x6c0924a8735b1⟩,
  ⟨0x7e382f455f, 0x7c0ac680b78f038000, 4508, 0x64ca209873b51⟩,
]

private theorem ok057 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 11, 52, 21]
      moves057 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node057 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 11, 52, 21] :=
  nodeCovered_of_slice ok057

private def moves058 : List LeafMove := [
  ⟨0x7e382f44fd, 0xf409c680b78f038000, 2377, 0x6c49a05387b12⟩,
  ⟨0x7e382f44fb, 0xec09c680b78f038000, 2675, 0x6c495873a10b2⟩,
  ⟨0x7e382f44f7, 0xdc09c680b78f038000, 4507, 0x64c910a875b32⟩,
  ⟨0x7e382f44ef, 0xbc09c680b78f038000, 4416, 0x6c4a1095873b2⟩,
  ⟨0x7e382f44df, 0x7c09c680b78f038000, 4735, 0x6c4a108739b52⟩,
]

private theorem ok058 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 11, 52, 19]
      moves058 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node058 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 11, 52, 19] :=
  nodeCovered_of_slice ok058

private def moves059 : List LeafMove := [
  ⟨0x7e382f43fc, 0xf007c680b78f038000, 329, 0x63b954ca87210⟩,
  ⟨0x7e382f43f9, 0xe407c680b78f038000, 312, 0x63ba9c5487012⟩,
  ⟨0x7e382f43f5, 0xd407c680b78f038000, 224, 0x654c3ab987201⟩,
  ⟨0x7e382f43f3, 0xcc07c680b78f038000, 206, 0x654c93ba87102⟩,
  ⟨0x7e382f43dd, 0x7407c680b78f038000, 2682, 0x63b9a87c40251⟩,
  ⟨0x7e382f43db, 0x6c07c680b78f038000, 4307, 0x63ab87c941052⟩,
  ⟨0x7e382f43d7, 0x5c07c680b78f038000, 949, 0x6c3b94a102875⟩,
  ⟨0x7e382f43cf, 0x3c07c680b78f038000, 7397, 0x36a87291cb054⟩,
]

private theorem ok059 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 11, 52, 15]
      moves059 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node059 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 11, 52, 15] :=
  nodeCovered_of_slice ok059

private def moves060 : List LeafMove := [
  ⟨0x7e382f437e, 0xf806c680b78f038000, 3741, 0x6c392a5487b01⟩,
  ⟨0x7e382f437d, 0xf406c680b78f038000, 9081, 0xc63a9548702b1⟩,
  ⟨0x7e382f437b, 0xec06c680b78f038000, 2376, 0x6c3a905487b21⟩,
  ⟨0x7e382f4377, 0xdc06c680b78f038000, 6736, 0x6c9032a8754b1⟩,
  ⟨0x7e382f435f, 0x7c06c680b78f038000, 4518, 0x63c902a874b15⟩,
]

private theorem ok060 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 11, 52, 13]
      moves060 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node060 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 11, 52, 13] :=
  nodeCovered_of_slice ok060

private def moves061 : List LeafMove := [
  ⟨0x7e382f42fd, 0xf405c680b78f038000, 2379, 0x6c39a05487b12⟩,
  ⟨0x7e382f42fb, 0xec05c680b78f038000, 4310, 0x6c398754a10b2⟩,
  ⟨0x7e382f42f7, 0xdc05c680b78f038000, 10033, 0x6c10a398754b2⟩,
  ⟨0x7e382f42df, 0x7c05c680b78f038000, 8635, 0xc63a871094b52⟩,
]

private theorem ok061 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 11, 52, 11]
      moves061 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node061 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 11, 52, 11] :=
  nodeCovered_of_slice ok061

private def moves062 : List LeafMove := [
  ⟨0x7e382f41fd, 0xf403c680b78f038000, 7000, 0x6c920543a87b1⟩,
  ⟨0x7e382f41fb, 0xec03c680b78f038000, 6999, 0x6ca10354987b2⟩,
  ⟨0x7e382f41f7, 0xdc03c680b78f038000, 3042, 0xc6879210a54b3⟩,
  ⟨0x7e382f41df, 0x7c03c680b78f038000, 3041, 0xc687a102934b5⟩,
]

private theorem ok062 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 11, 52, 7]
      moves062 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node062 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 11, 52, 7] :=
  nodeCovered_of_slice ok062

private def moves065 : List LeafMove := [
  ⟨0x7e381f8edc, 0x701dc700778f038000, 523, 0x6b4395a87c210⟩,
  ⟨0x7e381f8ecd, 0x341dc700778f038000, 3740, 0x6b390a5487c21⟩,
  ⟨0x7e381f8ecb, 0x2c1dc700778f038000, 4309, 0x6b398754a10c2⟩,
  ⟨0x7e381f8ec7, 0x1c1dc700778f038000, 7001, 0x6b910543a87c2⟩,
]

private theorem ok065 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 7, 56, 59]
      moves065 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node065 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 7, 56, 59] :=
  nodeCovered_of_slice ok065

private def moves066 : List LeafMove := [
  ⟨0x7e381f8e5e, 0x781cc700778f038000, 192, 0x6439cba587210⟩,
  ⟨0x7e381f8e5b, 0x6c1cc700778f038000, 4687, 0x4360a875bc912⟩,
  ⟨0x7e381f8e4f, 0x3c1cc700778f038000, 288, 0x63c954ba87021⟩,
]

private theorem ok066 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 7, 56, 57]
      moves066 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node066 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 7, 56, 57] :=
  nodeCovered_of_slice ok066

private def moves067 : List LeafMove := [
  ⟨0x7e381f8e1f, 0x7c1c4700778f038000, 9424, 0xc6439587ab210⟩,
]

private theorem ok067 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 7, 56, 56]
      moves067 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node067 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 7, 56, 56] :=
  nodeCovered_of_slice ok067

private def moves068 : List LeafMove := [
  ⟨0x7e381f87f8, 0xe00fc700778f038000, 9424, 0xb6439587ac210⟩,
  ⟨0x7e381f87e9, 0xa40fc700778f038000, 2478, 0x6b3950487ac21⟩,
  ⟨0x7e381f87e3, 0x8c0fc700778f038000, 7195, 0x6b9105a8743c2⟩,
  ⟨0x7e381f87d9, 0x640fc700778f038000, 9673, 0xb643987a0c521⟩,
  ⟨0x7e381f87cb, 0x2c0fc700778f038000, 4516, 0x63b910a874c25⟩,
  ⟨0x7e381f87c7, 0x1c0fc700778f038000, 3039, 0xb6a872109435c⟩,
]

private theorem ok068 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 7, 56, 31]
      moves068 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node068 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 7, 56, 31] :=
  nodeCovered_of_slice ok068

end IndependentCoreHeavy0005
