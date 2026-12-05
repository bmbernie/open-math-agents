import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0004

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves006 : List LeafMove := [
  ⟨0x7e07e3be0d, 0x341c0767887f038000, 5945, 0x63a785409c2b1⟩,
  ⟨0x7e07e3be07, 0x1c1c0767887f038000, 8273, 0x6a78543109c2b⟩,
]

private theorem ok006 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 59, 56]
      moves006 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node006 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 59, 56] :=
  nodeCovered_of_slice ok006

private def moves007 : List LeafMove := [
  ⟨0x7e07e3b72c, 0xb00e0767887f038000, 8556, 0xa63782549cb10⟩,
  ⟨0x7e07e3b729, 0xa40e0767887f038000, 5946, 0x63a784509b2c1⟩,
  ⟨0x7e07e3b725, 0x940e0767887f038000, 4794, 0xa6720543891bc⟩,
  ⟨0x7e07e3b723, 0x8c0e0767887f038000, 8275, 0x6a78435109b2c⟩,
  ⟨0x7e07e3b70d, 0x340e0767887f038000, 11422, 0xa3762904815cb⟩,
  ⟨0x7e07e3b70b, 0x2c0e0767887f038000, 9776, 0x36a7841092b5c⟩,
  ⟨0x7e07e3b707, 0x1c0e0767887f038000, 4793, 0xa7621043985cb⟩,
]

private theorem ok007 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 59, 28]
      moves007 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node007 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 59, 28] :=
  nodeCovered_of_slice ok007

private def moves008 : List LeafMove := [
  ⟨0x7e07e3b66c, 0xb00c8767887f038000, 5946, 0x63a785409c2b1⟩,
  ⟨0x7e07e3b666, 0x980c8767887f038000, 8274, 0x6a78543109c2b⟩,
  ⟨0x7e07e3b665, 0x940c8767887f038000, 12019, 0x60a784359c2b1⟩,
  ⟨0x7e07e3b64e, 0x380c8767887f038000, 9775, 0x36a7840192c5b⟩,
  ⟨0x7e07e3b647, 0x1c0c8767887f038000, 9774, 0x7a6914382c5b⟩,
]

private theorem ok008 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 59, 25]
      moves008 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node008 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 59, 25] :=
  nodeCovered_of_slice ok008

private def moves009 : List LeafMove := [
  ⟨0x7e07e3b378, 0xe0068767887f038000, 5945, 0x63a785409b2c1⟩,
  ⟨0x7e07e3b374, 0xd0068767887f038000, 4794, 0xa6720354891cb⟩,
  ⟨0x7e07e3b372, 0xc8068767887f038000, 8274, 0x6a78354019b2c⟩,
  ⟨0x7e07e3b371, 0xc4068767887f038000, 12019, 0x60a785439b2c1⟩,
  ⟨0x7e07e3b35c, 0x70068767887f038000, 11422, 0xa3762904815bc⟩,
  ⟨0x7e07e3b35a, 0x68068767887f038000, 9775, 0x36a7841092b5c⟩,
  ⟨0x7e07e3b356, 0x58068767887f038000, 4792, 0xa7621043985cb⟩,
  ⟨0x7e07e3b355, 0x54068767887f038000, 11418, 0xa0762943815cb⟩,
  ⟨0x7e07e3b353, 0x4c068767887f038000, 9773, 0x7a6914382b5c⟩,
  ⟨0x7e07e3b34e, 0x38068767887f038000, 11388, 0xa37692108cb54⟩,
  ⟨0x7e07e3b347, 0x1c068767887f038000, 8555, 0xa70692318cb54⟩,
]

private theorem ok009 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 59, 13]
      moves009 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node009 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 59, 13] :=
  nodeCovered_of_slice ok009

private def moves010 : List LeafMove := [
  ⟨0x7e07e3b2f4, 0xd0058767887f038000, 8275, 0x6a78543109c2b⟩,
  ⟨0x7e07e3b2dc, 0x70058767887f038000, 9776, 0x36a7841092c5b⟩,
  ⟨0x7e07e3b2d5, 0x54058767887f038000, 9773, 0x7a6913482c5b⟩,
]

private theorem ok010 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 59, 11]
      moves010 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node010 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 59, 11] :=
  nodeCovered_of_slice ok010

private def moves011 : List LeafMove := [
  ⟨0x7e07e3b1f8, 0xe0038767887f038000, 8273, 0x6a78543109b2c⟩,
  ⟨0x7e07e3b1dc, 0x70038767887f038000, 4793, 0xa7621043985bc⟩,
  ⟨0x7e07e3b1d9, 0x64038767887f038000, 9774, 0x7a6914382b5c⟩,
  ⟨0x7e07e3b1cd, 0x34038767887f038000, 8555, 0xa70692318bc54⟩,
]

private theorem ok011 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 59, 7]
      moves011 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node011 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 59, 7] :=
  nodeCovered_of_slice ok011

private def moves013 : List LeafMove := [
  ⟨0x7e07e39e9c, 0x701d0727887f038000, 5412, 0x64378ba59c210⟩,
  ⟨0x7e07e39e8e, 0x381d0727887f038000, 8912, 0x6378a1b549c20⟩,
  ⟨0x7e07e39e8d, 0x341d0727887f038000, 8912, 0x6378b0a549c21⟩,
  ⟨0x7e07e39e8b, 0x2c1d0727887f038000, 11038, 0x6738ba54910c2⟩,
  ⟨0x7e07e39e87, 0x1c1d0727887f038000, 12133, 0x67810ba5439c2⟩,
]

private theorem ok013 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 57, 58]
      moves013 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node013 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 57, 58] :=
  nodeCovered_of_slice ok013

private def moves014 : List LeafMove := [
  ⟨0x7e07e39e4e, 0x381c8727887f038000, 7962, 0x6378ba5490c21⟩,
  ⟨0x7e07e39e47, 0x1c1c8727887f038000, 12274, 0x6078ba5439c21⟩,
]

private theorem ok014 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 57, 57]
      moves014 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node014 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 57, 57] :=
  nodeCovered_of_slice ok014

private def moves015 : List LeafMove := [
  ⟨0x7e07e39e1e, 0x781c0727887f038000, 5411, 0x64378ca59b210⟩,
  ⟨0x7e07e39e0f, 0x3c1c0727887f038000, 7974, 0x637c854a90b21⟩,
]

private theorem ok015 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 57, 56]
      moves015 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node015 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 57, 56] :=
  nodeCovered_of_slice ok015

private def moves016 : List LeafMove := [
  ⟨0x7e07e397b8, 0xe00f0727887f038000, 5411, 0x64378ba59c210⟩,
  ⟨0x7e07e397aa, 0xa80f0727887f038000, 8086, 0x63785ab149c02⟩,
  ⟨0x7e07e397a9, 0xa40f0727887f038000, 8463, 0x6378b504a9c21⟩,
  ⟨0x7e07e397a6, 0x980f0727887f038000, 11695, 0x678a521b439c0⟩,
  ⟨0x7e07e397a3, 0x8c0f0727887f038000, 11694, 0x67b850143a9c2⟩,
  ⟨0x7e07e3979a, 0x680f0727887f038000, 5866, 0x6437a8b91c502⟩,
  ⟨0x7e07e39799, 0x640f0727887f038000, 5865, 0x6437b8a90c521⟩,
  ⟨0x7e07e3978e, 0x380f0727887f038000, 11761, 0x673a8921b4c50⟩,
  ⟨0x7e07e3978b, 0x2c0f0727887f038000, 9365, 0x637810ab94c25⟩,
  ⟨0x7e07e39787, 0x1c0f0727887f038000, 11024, 0x769a021b843c5⟩,
]

private theorem ok016 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 57, 30]
      moves016 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node016 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 57, 30] :=
  nodeCovered_of_slice ok016

private def moves017 : List LeafMove := [
  ⟨0x7e07e396ec, 0xb00d8727887f038000, 7958, 0x6378b5a490c21⟩,
  ⟨0x7e07e396ea, 0xa80d8727887f038000, 11354, 0x673ba894051c2⟩,
  ⟨0x7e07e396e6, 0x980d8727887f038000, 11852, 0x67851ab4390c2⟩,
  ⟨0x7e07e396e5, 0x940d8727887f038000, 12270, 0x6078b5a439c21⟩,
  ⟨0x7e07e396e3, 0x8c0d8727887f038000, 11450, 0x7609ab84315c2⟩,
  ⟨0x7e07e396dc, 0x700d8727887f038000, 5936, 0x64378ba90c251⟩,
  ⟨0x7e07e396ce, 0x380d8727887f038000, 9304, 0x63781a9b40c25⟩,
  ⟨0x7e07e396cd, 0x340d8727887f038000, 9962, 0x63078ba94c251⟩,
  ⟨0x7e07e396c7, 0x1c0d8727887f038000, 11904, 0x67189ab432c5⟩,
]

private theorem ok017 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 57, 27]
      moves017 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node017 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 57, 27] :=
  nodeCovered_of_slice ok017

private def moves018 : List LeafMove := [
  ⟨0x7e07e396bc, 0xf00d0727887f038000, 5412, 0x64378ca59b120⟩,
  ⟨0x7e07e396ae, 0xb80d0727887f038000, 8086, 0x63784ac159b02⟩,
  ⟨0x7e07e396ad, 0xb40d0727887f038000, 7958, 0x6378c4a590b12⟩,
  ⟨0x7e07e396ab, 0xac0d0727887f038000, 11354, 0x673ca895041b2⟩,
  ⟨0x7e07e396a7, 0x9c0d0727887f038000, 11339, 0x6743c81a590b2⟩,
  ⟨0x7e07e3969e, 0x780d0727887f038000, 5866, 0x6437a8c91b502⟩,
  ⟨0x7e07e3969d, 0x740d0727887f038000, 5936, 0x64378ca90b152⟩,
  ⟨0x7e07e3968f, 0x3c0d0727887f038000, 12935, 0x736941ac80b52⟩,
]

private theorem ok018 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 57, 26]
      moves018 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node018 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 57, 26] :=
  nodeCovered_of_slice ok018

end IndependentCoreHeavy0004
